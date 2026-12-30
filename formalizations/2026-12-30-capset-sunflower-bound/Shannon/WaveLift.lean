module

public import Shannon.WaveEval

@[expose] public section

/-!
# Retaining a signed comparison at the next rank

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
    M.Valid b (normalized b p k l a) (A M.V (k/l) v v) := by
  have r := M.fixed b hk hl
  have t := r.mul (Masks.run_ok b M p ((M.fixed b hl hk).mul ha))
  apply t.mono
  apply le_of_eq
  rw [A,A,← signed.scale M.V _ r.pos.le]
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

def selectPrice (p : Lift) (k : ℕ) (a c : Price) :=
  let v := ratio b p.bit
  Axial.line b p.support (v*c) (v*Price.fixed 1 k+a) * Y b p.bit

lemma select_ok (p : Lift) {k : ℕ} (hk : 0 < k)
    {a c : Price} {v w : ℝ} (ha : M.Valid b a v) (hc : M.Valid b c w) :
    M.Valid b (selectPrice b p k a c) (A M.V (1/k) w v) := by
  have r := M.vratio b p.bit
  have t := M.fixed b (by decide : 0 < 1) hk
  rw [Nat.cast_one] at t
  refine ((line_ok b M _ (r.mul hc) ((r.mul t).add ha)).mul (M.y b _)).mono ?_
  have g := (M.t p.bit).yp
  have e := signed_step M.V t.pos ha.pos hc.pos r.pos
  have h := signed.lower M.V ![1/k,S M.V ((M.t p.bit).v*w) ((M.t p.bit).v*(1/k)+v),
    S M.V ((M.t p.bit).v*v) w] 1
  have z := mul_le_mul_of_nonneg_right (h.trans e) g.le
  rw [(M.t p.bit).value,A_swap M.V (1/k) v w,mul_right_comm,div_mul_cancel₀ _ g.ne',
    one_mul] at z
  exact z

def follow (p : Lift) (m : ℕ) (z : Price × Price) :=
  let k := m^2
  let l := 2*k^2
  let u := selectPrice b p k z.1 z.2
  let t := Price.fixed (m-1) m * (z.2+Price.fixed 1 (2*m)*u)
  (t,normalized b p.program (k-1) l t + Price.fixed 1 l)

def ValidPair (n : ℕ) (z : Price × Price) :=
  M.Valid b z.1 (prefixPrice M.V M.q n).1 ∧ M.Valid b z.2 (prefixPrice M.V M.q n).2

lemma follow_ok (p : Lift) {n : ℕ} {z : Price × Price} (h : ValidPair b M n z) :
    ValidPair b M (n+1) (follow b p (2^(n+3)) z) := by
  let m := 2^(n+3)
  have hm : 1 < m := one_lt_pow₀ (by decide) (by omega)
  have hm₀ : 0 < m := by omega
  have hk : 1 < m^2 := one_lt_pow₀ hm (by decide)
  have hl : 0 < 2*(m^2)^2 := by positivity
  have t := (M.fixed b (Nat.sub_pos_of_lt hm) hm₀).mul
    (h.2.add ((M.fixed b (by decide : 0 < 1) (by positivity : 0 < 2*m)).mul
      (select_ok b M p (by positivity : 0 < m^2) h.1 h.2)))
  let x : ℝ := 1/2^(n+3)
  have e : (m:ℝ) = 2^(n+3) := by simp [m]
  have u : 0 < (2:ℝ)^(n+3) := by positivity
  simp only [Nat.cast_sub hm.le,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,e] at t
  rw [show 1 / ((2:ℝ)^(n+3))^2 = x^2 by rw [show x=1/2^(n+3) from rfl,div_pow,one_pow],
    show ((2:ℝ)^(n+3)-1) / 2^(n+3) = 1-x by unfold x; field_simp] at t
  have r := (normalized_ok b M p.program (Nat.sub_pos_of_lt hk) hl t).add
    (M.fixed b (by decide : 0 < 1) hl)
  simp only [Nat.cast_sub hk.le,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,e] at r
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
