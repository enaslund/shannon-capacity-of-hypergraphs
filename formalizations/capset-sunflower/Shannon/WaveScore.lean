module

public import Shannon.WaveCode
public import Shannon.ShortPrice
public import Shannon.RootPrice

@[expose] public section

/-!
# Lower bounds for the signed price

The two-row test first earns an asymmetric signed price. One ordered
position suffices to bound it. We then normalize the positive center
of the next comparison and apply a signed program.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent
open Shannon.Axial.Wave.Masks

structure Lift where
  bit : ℕ
  support : ℕ
  program : Program

variable (b : Book) (M : Market)

def normalized (p : Program) (k l : ℕ) (a : Price) :=
  Price.fixed k l * Masks.run b p (Price.fixed l k * a)

lemma normalized_ok (p : Program) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {a : Price} {v : ℝ} (ha : M.Valid b a v) :
    M.Valid b (normalized b p k l a) (A M.V (k / l) v v) := by
  have r := M.fixed b hk hl
  have t := r.mul (Masks.run_ok b M p ((M.fixed b hl hk).mul ha))
  apply t.mono
  apply le_of_eq
  rw [A, A, ← signed.scale M.V _ r.pos.le]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

def selectPrice (p : Lift) (k : ℕ) (a c : Price) :=
  let v := ratio b p.bit
  Axial.line b p.support (v * c) (v * Price.fixed 1 k + a) * Y b p.bit

lemma select_ok (p : Lift) {k : ℕ} (hk : 0 < k)
    {a c : Price} {v w : ℝ} (ha : M.Valid b a v) (hc : M.Valid b c w) :
    M.Valid b (selectPrice b p k a c) (A M.V (1 / k) w v) := by
  have r := M.vratio b p.bit
  have t := M.fixed b (by decide : 0 < 1) hk
  rw [Nat.cast_one] at t
  refine ((line_ok b M _ (r.mul hc) ((r.mul t).add ha)).mul (M.y b _)).mono ?_
  have g := (M.t p.bit).yp
  have e := signed_step M.V t.pos ha.pos hc.pos r.pos
  have h := signed.lower M.V ![1 / k, S M.V ((M.t p.bit).v * w) ((M.t p.bit).v * (1 / k) + v),
    S M.V ((M.t p.bit).v * v) w] 1
  have z := mul_le_mul_of_nonneg_right (h.trans e) g.le
  rw [(M.t p.bit).value, A_swap M.V (1 / k) v w, mul_right_comm, div_mul_cancel₀ _ g.ne',
    one_mul] at z
  exact z

def follow (p : Lift) (m : ℕ) (z : Price × Price) :=
  let k := m ^ 2
  let l := 2 * k ^ 2
  let u := selectPrice b p k z.1 z.2
  let t := Price.fixed (m - 1) m * (z.2 + Price.fixed 1 (2 * m) * u)
  (t, normalized b p.program (k - 1) l t + Price.fixed 1 l)

def ValidPair (t : ℝ) (n : ℕ) (z : Price × Price) :=
  M.Valid b z.1 (prefixPrice M.V t n).1 ∧ M.Valid b z.2 (prefixPrice M.V t n).2

lemma follow_ok (p : Lift) {t : ℝ} {n : ℕ} {z : Price × Price} (h : ValidPair b M t n z) :
    ValidPair b M t (n + 1) (follow b p (2 ^ (n + 3)) z) := by
  let m := 2 ^ (n + 3)
  have hm : 1 < m := one_lt_pow₀ (by decide) (by omega)
  have hm₀ : 0 < m := by omega
  have hk : 1 < m ^ 2 := one_lt_pow₀ hm (by decide)
  have hl : 0 < 2 * (m ^ 2) ^ 2 := by positivity
  have t := (M.fixed b (Nat.sub_pos_of_lt hm) hm₀).mul
    (h.2.add ((M.fixed b (by decide : 0 < 1) (by positivity : 0 < 2 * m)).mul
      (select_ok b M p (by positivity : 0 < m ^ 2) h.1 h.2)))
  let x : ℝ := 1 / 2 ^ (n + 3)
  have e : (m : ℝ) = 2 ^ (n + 3) := by simp [m]
  have u : 0 < (2 : ℝ) ^ (n + 3) := by positivity
  simp only [Nat.cast_sub hm.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, e] at t
  rw [show 1 / ((2 : ℝ) ^ (n + 3)) ^ 2 = x ^ 2
    by rw [show x = 1 / 2 ^ (n + 3) from rfl, div_pow, one_pow],
    show ((2 : ℝ) ^ (n + 3) - 1) / 2 ^ (n + 3) = 1 - x by unfold x; field_simp] at t
  have r := (normalized_ok b M p.program (Nat.sub_pos_of_lt hk) hl t).add
    (M.fixed b (by decide : 0 < 1) hl)
  simp only [Nat.cast_sub hk.le, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, e] at r
  unfold ValidPair
  rw [prefixPrice]
  dsimp only [follow]
  constructor
  · convert t using 1
    unfold x
    ring
  · convert r using 1
    unfold x
    congr 1
    · congr 1 <;> field_simp
    · field_simp

end Shannon.Axial.Wave

/-!
## Four levels of signed comparisons

Each signed comparison uses a separate program. The first result
determines the arm weight in the second comparison. All intermediate
estimates are increasing in the previously certified quantities.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent

open Shannon.Axial.Wave.Masks

variable (b : Book) (M : Market)

open Layer.Active.Projective

/-- The two inner contacts price the two branches of the Fano square.
The outer contact combines them. Before taking the square root we
restore the second factor of `scale` so the result has the same units. -/
def fanoPrice (i j k : ℕ) : Price :=
  let u := support b i (N 16) (N 12)
  let v := triple b (5 + 3 * j) (N 4) (N 2)
  let q := support b k u v
  Price.mean 1 1 (Nat.sqrt (Tangent.scale * q.ref)) (N 1) q

private lemma fanoPrice_ok (i j k : ℕ) : M.Valid b (fanoPrice b i j k) (fano M.V) := by
  have u := (M.literal b 16).support (M.literal b 12) i
  have v := triple_ok b M (5 + 3 * j) (M.literal b 4) (M.literal b 2)
  have a := u.support v k
  exact Price.Valid.mean (M.bounded b) (M.one b) a _ (by decide)
    (Real.sqrt_pos.mpr a.pos) (by
      rw [one_pow, one_mul, pow_one, fano, show (1 : ℕ) + 1 = 2 by rfl, Real.sq_sqrt a.pos.le])

/-- The first three steps have individual signed programs.
At each later step we use the common signed supporting line. -/
def tower (r r₂ r₃ : Program) (s : List ℕ) : ℕ → Price × Price
  | 0 => (N 1, N 4)
  | n + 1 =>
    let (a, c) := tower r r₂ r₃ s n
    let t := c + a
    (if n = 1 then fanoPrice b 182 6 270 else Axial.line b (s[n]?.getD 0) (N (2 ^ (n + 1))) a,
      N 4 * (if n < 3 then Masks.run b (if n = 0 then r else if n = 1 then r₂ else r₃) t
             else t + b.direct 1))

lemma tower_ok (r r₂ r₃ : Program) (s : List ℕ) (n : ℕ) :
    M.Valid b (tower b r r₂ r₃ s n).1 (pt M.V n) ∧
    M.Valid b (tower b r r₂ r₃ s n).2 (total M.V n) := by
  have four := M.literal b 4
  induction n with
  | zero => exact ⟨M.one b, four⟩
  | succ n h =>
    have d := M.num b (by positivity : 0 < 2 ^ (n + 1))
    rw [Nat.cast_pow, Nat.cast_ofNat] at d
    rw [tower, Layer.Active.Projective.pt, Layer.Active.Projective.total]
    refine ⟨?_, four.mul ?_⟩
    · dsimp only
      split
      · exact (fanoPrice_ok b M _ _ _).mono (le_max_right _ _)
      · exact line_ok b M _ d h.1
    have t := h.2.add h.1
    split
    · exact Masks.run_ok b M _ t
    · exact (t.add (M.coeff b)).mono (by
        rw [add_comm]
        simpa using rate_line M.V one_pos t.pos)

/-- Reuse the same signed comparisons at several outside lengths. -/
structure Test where
  gate : Program
  first : Program
  second : Program
  third : Program
  lines : List ℕ
  rankTwo : Program
  rankThree : Lift
  rankFour : Lift

def armPrice (s : Test) (x : Price) :=
  let g := Masks.run b s.gate (N 2 + x)
  let f := (tower b s.first s.second s.third s.lines 15).2 * Price.fixed 1 ((2 ^ 17) ^ 2)
  Price.fixed 3 4 * (g * Price.fixed 1 8 + f * Price.fixed 1 8)

variable {x : Price} {t : ℝ}

lemma arm_ok (s : Test) (hx : M.Valid b x t) :
    M.Valid b (armPrice b s x) (arm M.V t) := by
  have g : M.Valid b _ (gateValue M.V t) := Masks.run_ok b M s.gate ((M.two b).add hx)
  have a : M.Valid b (Price.fixed 3 4) (3 / 4) := by
    simpa using M.rational b 3 4
  have d : M.Valid b (Price.fixed 1 8) (1 / 8) := by
    simpa using M.rational b 1 8
  have f := (tower_ok b M s.first s.second s.third s.lines 15).2.mul
    (M.fixed b (by decide : 0 < 1) (by decide : 0 < (2 ^ 17) ^ 2))
  rw [Nat.cast_one, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_one_div] at f
  have z := a.mul ((g.mul d).add (f.mul d))
  rw [mul_one_div, mul_one_div] at z
  exact z

def scorePrice (s : Test) (x : Price) :=
  let a := armPrice b s x
  let h := follow b s.rankThree 8 (a, normalized b s.rankTwo 1 32 a)
  let z := follow b s.rankFour 16 h
  Price.fixed 193 256 * z.2 + Price.fixed 945 3968 * h.2

lemma scorePrice_ok (s : Test) (hx : M.Valid b x t) :
    M.Valid b (scorePrice b s x) (blend M.V t) := by
  have a := arm_ok b M s hx
  have g := normalized_ok b M s.rankTwo (by decide : 0 < 1) (by decide : 0 < 32) a
  rw [Nat.cast_one, Nat.cast_ofNat, ← second] at g
  let y := armPrice b s x
  have h : ValidPair b M t 0 (y, normalized b s.rankTwo 1 32 y) := ⟨a, g⟩
  have c := follow_ok b M s.rankThree h
  have e := follow_ok b M s.rankFour c
  have l : M.Valid b (Price.fixed 193 256) (193 / 256) := by
    simpa using M.rational b 193 256
  have f : M.Valid b (Price.fixed 945 3968) (945 / 3968) := by
    simpa using M.rational b 945 3968
  exact (l.mul e.2).add (f.mul c.2)

def scoreRow (s : Test) := scorePrice b s (b.direct 0) * b.inverse 4

lemma scoreRow_ok (s : Test) : M.Valid b (scoreRow b s) 1 := by
  have h := scorePrice_ok b M s (M.pointCost b)
  exact (h.mul (M.inverse b 4)).mono (mul_inv_cancel₀ h.pos.ne').le

def averageRow (s : Test) (n m : ℕ) :=
  match ShortPrice.average b n m with
  | .none => N 1
  | some w => scorePrice b s w * b.inverse (meanKey n)

lemma averageRow_ok (s : Test) (n m : ℕ) : M.Valid b (averageRow b s n m) 1 := by
  unfold averageRow
  split
  · exact M.one b
  · rename_i e
    have h := scorePrice_ok b M s (ShortPrice.average_ok M b e)
    have i := M.toPanel.inverse b (meanKey n)
    rw [M.mean] at i
    exact (h.mul i).mono (mul_inv_cancel₀ h.pos.ne').le

end Shannon.Axial.Wave
