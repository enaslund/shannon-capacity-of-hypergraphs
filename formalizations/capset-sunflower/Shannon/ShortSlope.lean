module

public import Shannon.WaveRank
public import Shannon.WaveBoard
public import Shannon.ShortRecurrence

@[expose] public section

/-!
# Propagating the finite gain

Increasing both arms of a signed comparison loses at most the price
of its center under rescaling. At the three symmetric comparisons
the common center rate reduces this loss.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active

variable {V : Global cap} {a b c d e g k r : ℝ}

private lemma grow (V : Global cap) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (le : c ≤ b) (hg : 0 ≤ g) (hd : b + g ≤ d) (he : c + g ≤ e)
    (h : r * b ≤ A V a b c - a) : A V a b c + r * g ≤ A V a d e := by
  have hx : 0 ≤ d := by linarith
  have hy : 0 ≤ e := by linarith
  have u : A V 1 0 0 ≤ 1 := by
    have p := signed.upper V (w := ![1, 0, 0]) (by intro i; fin_cases i <;> norm_num)
    simpa [A, Fin.sum_univ_succ] using p
  have p : (b + g) * A V a b c ≤ b * A V a d e + (a * g) * A V 1 0 0 := by
    rw [A, A, A, ← signed.scale V _ (by positivity : 0 ≤ b + g)]
    refine signed.mix V (by intro i; fin_cases i <;> simp [ha, hx, hy])
      (by intro i; fin_cases i <;> norm_num) hb.le (by positivity) ?_
    intro i
    fin_cases i <;> simp
    · exact le_of_eq (by ring)
    · linarith only [mul_le_mul_of_nonneg_left hd hb.le]
    · linarith only [mul_le_mul_of_nonneg_left he hb.le, mul_le_mul_of_nonneg_right le hg]
  apply le_of_mul_le_mul_left _ hb
  linarith only [p, mul_le_mul_of_nonneg_right h hg,
    mul_le_mul_of_nonneg_left u (mul_nonneg ha hg)]

def discount (V : Global cap) (k : ℝ) := 1 - k * (1 - rate V)

private lemma disc_le (V : Global cap) (hk : 0 ≤ k) : discount V k ≤ 1 :=
  sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr (rate_le V)))

lemma discount_pos (V : Global cap) (hk : 0 ≤ k) (he : k ≤ 1) : 0 < discount V k := by
  unfold discount
  linarith only [he, mul_le_mul_of_nonneg_left (rate_lower V) hk]

lemma discount_mul (V : Global cap) {j : ℝ} (hk : 0 ≤ k) (hj : 0 ≤ j) :
    discount V (j + k) ≤ discount V k * discount V j := by
  unfold discount
  linarith only [mul_nonneg (mul_nonneg hk hj) (sq_nonneg (1 - rate V))]

private lemma symmetric (V : Global cap) (ha : 0 < a) (hb : 0 < b)
    (hg : 0 ≤ g) (hd : b + g ≤ d) (e : a ≤ k * b) :
    A V a b b + discount V k * g ≤ A V a d d := by
  refine grow V ha.le hb hb.le le_rfl hg hd hd ?_
  unfold discount
  linarith only [rate_line V ha hb, mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (rate_le V))]

private structure Rise (s t : ℝ × ℝ) (l g : ℝ) : Prop where
  floor : l ≤ s.1
  side : s.1 ≤ s.2
  arm : s.1 + g ≤ t.1
  full : s.2 + g ≤ t.2

variable {q v : ℝ}

/-- A supporting line of S at exponent (t−1)/(2t−1) converts an upper
bound for S(2,1) into a lower bound for the signed slope. -/
lemma rate_of_two (V : Global cap) {t : ℝ} (ht : 1 < t) (hS : S V 2 1 ≤ t) :
    1 / (t - 1) ≤ rate V := by
  let z := 2 * t - 1
  have hz : 0 < z := by unfold z; linarith
  have he : 1 - (t - 1) / z = t / z := by field_simp; unfold z; ring
  obtain ⟨u, hu⟩ := Contact.exists_at V (div_pos (sub_pos.mpr ht) hz)
    ((div_lt_one hz).mpr (by unfold z; linarith))
  have l := (u.line (by norm_num : (0 : ℝ) ≤ 2) one_pos).trans hS
  have h := ((equalArms (W := V) (rate_line V)).step u).le_rate
  have g := u.py
  rw [hu, he] at h l g
  have a : 2 * (t - 1) ≤ t * (z * u.y - 1) * u.v := by
    have hx := u.xp
    have hy := u.yp
    unfold Contact.v
    field_simp at l ⊢
    linarith only [l]
  have b : t * u.v ≤ 2 * z * (1 - u.y) * rate V := by
    field_simp at h
    linarith only [h]
  have c : 0 ≤ z * u.y - 1 := by linarith only [(div_le_iff₀ hz).mp g, ht]
  have d := mul_le_mul_of_nonneg_left b c
  have p : 0 ≤ rate V := le_trans (by norm_num) (rate_lower V)
  apply (div_le_iff₀ (sub_pos.mpr ht)).mpr
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  unfold z at a d
  linarith only [a, d, mul_nonneg p (sq_nonneg ((2 * t - 1) * u.y - t))]

lemma half_rate (V : Global cap) : 1 / 2 ≤ rate V := by
  have h : S V 2 1 ≤ 2 + 1 := by
    simpa [S, Fin.sum_univ_two] using
      ordered.upper V (w := ![(2 : ℝ), 1]) (by intro i; fin_cases i <;> norm_num)
  simpa using rate_of_two V (by norm_num) h

private lemma projective_floor (V : Global cap) (n : ℕ) : 11 / 32 ≤
    Projective.fraction V (n + 1) := by
  induction n with
  | zero =>
    norm_num [Projective.fraction, Projective.total, Projective.pt]
    linarith [rate_line V zero_lt_one (by norm_num : (0 : ℝ) < 5), half_rate V]
  | succ n ih =>
    unfold Projective.fraction at *
    rw [le_div_iff₀ (by positivity)] at ih ⊢
    let b := Projective.total V (n + 1) + Projective.pt V (n + 1)
    have e : b ≤ A V 1 b b := signed.lower V ![1, b, b] 1
    rw [Projective.total, show n + 1 + 1 + 2 = n + 1 + 2 + 1 by omega, pow_succ (2 : ℝ) (n + 1 + 2)]
    dsimp only [b] at *
    linarith only [e, ih, (Projective.pt_bounds V (n + 1)).1]

lemma arm_lower (V : Global cap) (hq : 1 / 2 ≤ q) : 0.313 ≤ arm V q := by
  have g : rate V + (2 + q) ≤ gateValue V q := by
    simpa only [mul_one, gateValue] using rate_line V zero_lt_one (by linarith : 0 < 2 + q)
  unfold arm
  linarith only [g, hq, half_rate V, projective_floor V 14]

private lemma second_rise (V : Global cap) (hq : 1 / 2 ≤ q) (hv : q ≤ v) :
    Rise (prefixPrice V q 0) (prefixPrice V v 0) 0.313 (3 / 32 * discount V 0.5 * (v - q)) := by
  let g := 3 / 32 * discount V 0.4 * (v - q)
  have gg : 0 ≤ g := mul_nonneg (mul_nonneg (by norm_num)
    (discount_pos V (by norm_num) (by norm_num)).le) (sub_nonneg.mpr hv)
  have le := arm_lower V hq
  have b : arm V q + g ≤ arm V v := by
    have r := symmetric V zero_lt_one (by linarith : 0 < 2 + q) (sub_nonneg.mpr hv)
      (d := 2 + v) (by linarith) (by linarith : (1 : ℝ) ≤ 0.4 * (2 + q))
    unfold arm gateValue g
    linarith only [r]
  have e : 3 / 32 * discount V 0.5 * (v - q) ≤ discount V 0.1 * g := by
    have h := discount_mul V (by norm_num : (0 : ℝ) ≤ 0.1) (by norm_num : (0 : ℝ) ≤ 0.4)
    norm_num at h
    unfold g
    norm_num
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv)]
  refine ⟨le, signed.lower V ![1 / 32, arm V q, arm V q] 1,
    (add_le_add le_rfl (e.trans (mul_le_of_le_one_left gg (disc_le V (by norm_num))))).trans b, ?_⟩
  exact (add_le_add le_rfl e).trans (symmetric V (by norm_num : (0 : ℝ) < 1 / 32)
    (by linarith : 0 < arm V q) gg b (by linarith))

private lemma advance {n : ℕ} {x l y j H : ℝ}
    (h : Rise (prefixPrice V q n) (prefixPrice V v n) l (H * discount V j * (v - q))) (hv : q ≤ v)
    (bounds : x = 1 / 2 ^ (n + 3) ∧ 0 ≤ j ∧ j ≤ 1 ∧ 0 < l ∧ 0 ≤ H ∧ 0 < x ∧ x < 1 ∧
      0 ≤ y ∧ x ^ 2 ≤ (1 - y) * l ∧ 0 ≤ k ∧ (1 - x ^ 2) * x ^ 2 / 2 ≤ k *
        ((1 - x) * ((1 + x / 2) * l)) := by norm_num) :
    Rise (prefixPrice V q (n + 1)) (prefixPrice V v (n + 1)) ((1 - x) * ((1 + x / 2) * l))
      (((1 - x) * (1 + x * y / 2) * H) * discount V (j + k) * (v - q)) := by
  obtain ⟨hx, hj, hj', hl, hH, hx', hx₁, hy, hy', hk, hc⟩ := bounds
  let a (p : ℝ) := (prefixPrice V p n).1
  let c (p : ℝ) := (prefixPrice V p n).2
  let t (p : ℝ) := (1 - x) * (c p + x * A V (x ^ 2) (c p) (a p) / 2)
  let g := H * discount V j * (v - q)
  let G := (1 - x) * (1 + x * y / 2) * g
  have hx₀ := sub_pos.mpr hx₁
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg hH (discount_pos V hj hj').le) (sub_nonneg.mpr hv)
  have hG : 0 ≤ G := by unfold G; positivity
  have la : l ≤ a q := h.floor
  have ac : a q ≤ c q := h.side
  have p := hl.trans_le la
  have r := p.trans_le ac
  have b : c q ≤ A V (x ^ 2) (c q) (a q) := signed.lower V ![x ^ 2, c q, a q] 1
  have lt : (1 - x) * ((1 + x / 2) * l) ≤ t q := by
    apply mul_le_mul_of_nonneg_left _ hx₀.le
    linarith only [la.trans ac, mul_le_mul_of_nonneg_left ((la.trans ac).trans b) hx'.le]
  have e : 0 ≤ 1 - y := nonneg_of_mul_nonneg_left ((sq_nonneg x).trans hy') hl
  have earlier := grow V (sq_nonneg x) r p.le ac hg (d := c v) (e := a v)
    h.full h.arm (r := y) (by linarith only [b, hy', mul_le_mul_of_nonneg_left (la.trans ac) e])
  have arm : t q + G ≤ t v := by
    have m : c q + g ≤ c v := h.full
    unfold t G
    linarith only [mul_le_mul_of_nonneg_left m hx₀.le,
      mul_le_mul_of_nonneg_left earlier (mul_nonneg hx₀.le hx'.le)]
  let d := (1 - x ^ 2) * x ^ 2 / 2
  have hd : 0 < d := by
    have : 0 < 1 - x ^ 2 := by nlinarith
    unfold d
    positivity
  have cmp := symmetric V hd (lt_of_lt_of_le (by positivity) lt) hG arm
    (hc.trans (mul_le_mul_of_nonneg_left lt hk))
  have z : (1 - x) * (1 + x * y / 2) * H * discount V (j + k) * (v - q) ≤ discount V k * G := by
    have q' := mul_le_mul_of_nonneg_left (discount_mul V hk hj)
      (by positivity : 0 ≤ (1 - x) * (1 + x * y / 2) * H * (v - q))
    unfold G g; linarith only [q']
  rw [prefixPrice, prefixPrice, ← hx]
  refine ⟨lt, ?_, (add_le_add le_rfl
    (z.trans (mul_le_of_le_one_left hG (disc_le V hk)))).trans arm, ?_⟩
  · exact (signed.lower V ![d, t q, t q] 1).trans (le_add_of_nonneg_right (by positivity))
  · change A V d (t q) (t q) + x ^ 4 / 2 + _ ≤ A V d (t v) (t v) + x ^ 4 / 2
    linarith only [cmp, z]

lemma early_floors (V : Global cap) (hq : 1 / 2 ≤ q) :
    0.29 ≤ (prefixPrice V q 1).1 ∧ 0.28 ≤ (prefixPrice V q 2).1 ∧
      0.28 ≤ blend V q := by
  have f := second_rise V hq le_rfl
  have u := advance (k := 0.03) (y := 0.95) (x := 1 / 8) f le_rfl
  have r := advance (k := 0.01) (y := 0.986) (x := 1 / 16) u le_rfl
  have a : 0.29 ≤ (prefixPrice V q 1).1 := le_trans (by norm_num) u.floor
  have b : 0.28 ≤ (prefixPrice V q 2).1 := le_trans (by norm_num) r.floor
  refine ⟨a, b, ?_⟩
  unfold blend
  linarith only [a.trans u.side, b.trans r.side]

def lowPrice (V : Global cap) (v : ℝ) (n : ℕ) :=
  A V ((1 / 2 ^ (n + 3)) ^ 2) (prefixPrice V v n).2 (prefixPrice V v n).1

/-- A change of the entry price reaches a two-row selector through
both inputs of the signed comparison. -/
private lemma low_rise {n : ℕ} {l y : ℝ}
    (h : Rise (prefixPrice V q n) (prefixPrice V v n) l g)
    (hl : 0 < l) (hg : 0 ≤ g) (hy : y ≤ 1) (hx : (1 / 2 ^ (n + 3)) ^ 2 ≤ (1 - y) * l) :
    lowPrice V q n + y * g ≤ lowPrice V v n := by
  let x : ℝ := 1 / 2 ^ (n + 3)
  let a := (prefixPrice V q n).1
  let c := (prefixPrice V q n).2
  have hc : l ≤ c := h.floor.trans h.side
  have base : c ≤ A V (x ^ 2) c a := signed.lower V ![x ^ 2, c, a] 1
  exact grow V (sq_nonneg x) (hl.trans_le hc) (hl.le.trans h.floor) h.side hg h.full h.arm
    (by unfold x at base; linarith only [base, hx,
      mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hy)])

def lowGain₂ (V : Global cap) := 0.95 * (3 / 32 * discount V 0.5)
def lowGain₃ (V : Global cap) := 0.986 * ((1 - 1 / 8) * (1 + 1 / 8 * 0.95 / 2) *
    (3 / 32) * discount V 0.53)

lemma low_gains (V : Global cap) (hq : 1 / 2 ≤ q) (hv : q ≤ v) :
    lowPrice V q 0 + lowGain₂ V * (v - q) ≤ lowPrice V v 0 ∧
    lowPrice V q 1 + lowGain₃ V * (v - q) ≤ lowPrice V v 1 := by
  have f := second_rise V hq hv
  have u := advance (k := 0.03) (y := 0.95) (x := 1 / 8) f hv
  rw [show (0.5 : ℝ) + 0.03 = 0.53 by norm_num] at u
  have hv' := sub_nonneg.mpr hv
  have a := discount_pos V (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num)
  have b := discount_pos V (by norm_num : (0 : ℝ) ≤ 0.53) (by norm_num)
  unfold lowGain₂ lowGain₃
  rw [mul_assoc (0.95 : ℝ), mul_assoc (0.986 : ℝ)]
  exact ⟨low_rise f (by norm_num) (by positivity) (by norm_num) (by norm_num),
    low_rise u (by norm_num) (by apply mul_nonneg _ hv'; exact mul_nonneg (by norm_num) b.le)
      (by norm_num) (by norm_num)⟩

/-- Margin in the active price from an additional amount in both arms. -/
lemma prefix_shift {n : ℕ} {j : ℝ} (hg : 0 ≤ g)
    (ht : 0 < (prefixPrice V q (n + 1)).1)
    (he : (1 - (1 / 2 ^ (n + 3)) ^ 2) * (1 / 2 ^ (n + 3)) ^ 2 / 2 ≤ j *
      (prefixPrice V q (n + 1)).1) :
    let x : ℝ := 1 / 2 ^ (n + 3)
    let u := (prefixPrice V q (n + 1)).1 + g
    (prefixPrice V q (n + 1)).2 + discount V j * g ≤
      A V ((1 - x ^ 2) * x ^ 2 / 2) u u + (1 - (1 - x ^ 2)) * x ^ 2 / 2 := by
  intro x u
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  have ha : 0 < (1 - x ^ 2) * x ^ 2 / 2 := by
    have : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have f := symmetric V ha ht hg (d := u) le_rfl he
  have e : (prefixPrice V q (n + 1)).2 =
      A V ((1 - x ^ 2) * x ^ 2 / 2) (prefixPrice V q (n + 1)).1
        (prefixPrice V q (n + 1)).1 + x ^ 4 / 2 := by
    rw [prefixPrice]
  rw [e]
  linarith only [f]

end Shannon.Axial.Wave

/-!
## A second halving of the outside count

The point entry decreases with the number of available axes. A local
lower estimate for a signed selector therefore holds on all the
components obtained by thinning. Taking the binomial mean keeps the
increment on precisely the low arm.
-/

namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

variable {V : Global cap} {r : ℝ} {n : ℕ}

lemma low_shift (V : Global cap) (k : ℕ) (ι : Type) [Fintype ι]
    (e : ∀ v ≥ 1 / 2, ∀ u ≥ v, lowPrice V v n + r * (u - v) ≤ lowPrice V u n) :
    LowValue (E := ι → F) (some k) V (n + 2) Active.Wave.either
      (lowPrice V (Short.entry V k) n + r * Short.surplus V k) := by
  let z i := lowPrice V (Short.entry V i) n
  have localPrice (i) : ScopedValue (E := ι → F) (some i) V (n + 2) Active.Wave.either (z i) := by
    exact (prefix_valid ι (Short.valid V _ i) n).2
  have w := low_thin localPrice k
  let v := Short.entry V k
  have le : lowPrice V v n + r * Short.surplus V k ≤ bin k z := by
    let p i := lowPrice V v n + r * (Short.entry V i - v)
    refine le_trans (b := bin k p) ?_ (bin.mono k fun i hi =>
      e v ((Short.entry_bounds V k).1) _ (Short.entry_anti V hi))
    unfold p Short.surplus
    rw [bin.add, bin.const, bin.mul, bin.sub k (Short.entry V) (fun _ => v), bin.const]
  intro β G L s c f a hc
  refine le_trans ?_ (w f a hc)
  have hx : 0 ≤ 1 - (1 : ℝ) / 2 ^ (n + 2 + 1) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity))
    (Finset.sum_nonneg fun i _ => hc i)

end Shannon.Axial.Wave
