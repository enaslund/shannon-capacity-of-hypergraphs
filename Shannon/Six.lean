module

public import Shannon.Dual
public import Shannon.Products

@[expose] public section

/-!
# Six-place arithmetic for the two main bounds

At six decimal places the asymmetric estimate can be proved without the
two mixed lengths or the two slack budgets. It suffices to take a smaller
linear displacement and use a quadratic minorant for its two logarithms.

The capacity values themselves are the suprema over codes from Capacity.
-/

noncomputable section

namespace Shannon.Six

open Real Set

/-- A short, rational comparison against a binary logarithm. -/
private theorem log_upper {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (h : r < ∑ i ∈ Finset.range 11, (a * 0.6931471803)^i / Nat.factorial i) :
    rightBound r < a := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  apply (Real.log_lt_iff_lt_exp hr).2
  exact h.trans_le ((Real.sum_le_exp_of_nonneg (by positivity) 11).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le ha)))

set_option maxRecDepth 4000 in
theorem sunflower_log : rightBound 1.583327 < 0.6629595 := by
  apply log_upper (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4000 in
theorem capset_log : rightBound 2.242190 < 1.16490856 := by
  apply log_upper (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxRecDepth 4000 in
theorem preliminary_log : rightBound 2.242 < 1.16484 := by
  apply log_upper (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : rightBound x < rightBound y) : x < y := by
  exact (Real.log_lt_log_iff hx hy).mp
    ((div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h)

private theorem shift_log {x : ℝ} (hx : 0 < x) (k : ℕ) :
    rightBound x = k + rightBound (x / 2^k) := by
  have h := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [rightBound, rightBound, Real.log_div hx.ne' (by positivity), Real.log_pow]
  field_simp
  ring

set_option maxRecDepth 4000 in
theorem ordinary_log {u : ℝ} (hu : 192.7503 ≤ u) :
    rightBound u ≤ 7.59059 + (u - 192.7503)/133.5 := by
  have h : rightBound (192.7503 / 2^7) < 0.59059 := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h' := shift_log (x := 192.7503) (by norm_num) 7
  norm_num only [Nat.cast_ofNat] at h'
  have hu' : 0 < u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < u / 192.7503 from by positivity)
  rw [Real.log_div hu'.ne' (by norm_num)] at hlog
  have hc : rightBound u - rightBound 192.7503 ≤ (u-192.7503)/133.5 := by
    rw [rightBound, rightBound, ← sub_div, div_le_iff₀ (Real.log_pos (by norm_num))]
    norm_num [div_eq_mul_inv] at hlog ⊢
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr hu)]
  linarith

set_option maxRecDepth 4000 in
theorem arm_log {z : ℝ} (hz : 0 < z) (hz' : z ≤ 274.82) :
    rightBound z ≤ 8.103 := by
  have h : rightBound (274.82 / 2^8) < 0.103 := by
    apply log_upper (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h' := shift_log (x := 274.82) (by norm_num) 8
  norm_num only [Nat.cast_ofNat] at h'
  have hx : rightBound z ≤ rightBound 274.82 :=
    div_le_div_of_nonneg_right (Real.log_le_log hz hz') (Real.log_pos (by norm_num)).le
  linarith

/-- A conservative displacement of the two ordinary arms. -/
def shift (u : ℝ) : ℝ := 0.206 * (u - 192) / 256

theorem shift_range {u : ℝ} (hu : 192.7503 ≤ u) (hu' : u ≤ 194.61) :
    0 ≤ shift u ∧ shift u ≤ 0.00211 := by
  unfold shift
  constructor <;> linarith

theorem shift_le_secant {u z : ℝ} (hu : 192.7503 ≤ u) (hu' : u ≤ 194.61)
    (hz : 64 + 1.0833*u ≤ z) :
    shift u ≤ (u-192)/256 * (1 - 2.2422*u/(2*z)) := by
  have hs : 0.206 ≤ 1 - 2.2422*u/(2*z) := by
    rw [le_sub_comm, div_le_iff₀ (by linarith)]
    linarith
  unfold shift
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ u-192 by linarith)]

private lemma log_tangent {x : ℝ} (hx : 0 < x) : 1 - 1/x ≤ Real.log x := by
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at this
  rw [one_div]
  linarith

/-- Combine the logs *before* bounding them. The coefficient of log(1+t)
is the small difference a-b, and the remaining loss is quadratic. -/
theorem shift_gain {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.00211)
    (hab : 0.002692 ≤ a-b) (hb : 0 ≤ b) (hb' : b ≤ 0.06729) :
    (0.002692 * t - 0.071 * t^2) / 0.69315 ≤
      a * rightBound (1+t) + b * rightBound (1-t) := by
  have hp : 0 < 1+t := by linarith
  have hm : 0 < 1-t := by linarith
  have ht2 := mul_self_le_mul_self ht ht'
  have hsq : 0 < 1-t^2 := by nlinarith
  have pl : t-t^2 ≤ Real.log (1+t) := by
    refine le_trans ?_ (log_tangent hp)
    rw [le_sub_comm, div_le_iff₀ hp]
    nlinarith [pow_nonneg ht 3]
  have ml : -1.001*t^2 ≤ Real.log (1-t^2) := by
    refine le_trans ?_ (log_tangent hsq)
    rw [le_sub_comm, div_le_iff₀ hsq]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)]
  have comb : Real.log (1-t^2) = Real.log (1+t) + Real.log (1-t) := by
    rw [← Real.log_mul hp.ne' hm.ne', show 1-t^2 = (1+t)*(1-t) by ring]
  have h₁ := (mul_le_mul_of_nonneg_left pl (by norm_num : (0:ℝ) ≤ 0.002692)).trans
    (mul_le_mul_of_nonneg_right hab (Real.log_nonneg (by linarith)))
  have h₂ := (mul_le_mul_of_nonpos_right hb' (show -1.001*t^2 ≤ 0 by nlinarith)).trans
    (mul_le_mul_of_nonneg_left ml hb)
  rw [comb] at h₂
  rw [rightBound, rightBound, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine le_trans (b := (0.002692 * t - 0.071 * t^2) / Real.log 2) ?_ ?_
  · exact div_le_div_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left ht' ht])
      hlog (by linarith [Real.log_two_lt_d9])
  · apply div_le_div_of_nonneg_right _ hlog.le
    nlinarith [sq_nonneg t]

/-- The quadratic is concave. A nonnegative multiple of the product of
the distances to the two endpoints certifies its lower bound. -/
theorem corrected_arithmetic {u : ℝ} (hu : 192.7503 ≤ u) (hu' : u ≤ 194.61) :
    1.16490856 ≤ 1.16777881 - 0.00002663 -
      0.00036900001 * (7.59059 + (u-192.7503)/133.5) - 0.00000555 * 8.103 +
      (0.002692 * shift u - 0.071 * (shift u)^2) / 0.69315 := by
  unfold shift
  norm_num [div_eq_mul_inv] at hu hu' ⊢
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'), hu, hu']

end Shannon.Six
