module

public import F2Corners.Marginals

/-!
# Checking the label budget and the rate

All entropy intervals have the same positive scale. After scaling
the target logarithm too, the last comparisons are linear inequalities.
-/

@[expose] public section
namespace F2Corners.Certificate

open Real

private lemma target : Log.factor * log 3.53915 ≤ 2004852700443 := by
  have hi := (Log.bounds 353915).2
  have lo := (Log.bounds 100000).1
  rw [show Log.estimate 353915 = 20267345535263 by decide +kernel] at hi
  rw [show Log.estimate 100000 = 18262492834822 by decide +kernel] at lo
  rw [show (3.53915 : ℝ) = 353915 / 100000 by norm_num,
      log_div (by norm_num) (by norm_num)]
  push_cast at hi lo
  linarith

set_option maxHeartbeats 2000000 in
private lemma comparison :
    A (word rows) < 3 * D (word rows) pigment ∧ 0 < D (word rows) pigment ∧
    D (word rows) pigment * 2004852700443 < L (word rows) * 1099511627776 := by
  have h := joint
  have hx := bound_x
  have hy := bound_y
  have hz := bound_z
  have hyz := bound_yz
  have hxz := bound_xz
  have hxy := bound_xy
  have hb := bound_by
  have hc := bound_cz
  have hd := bound_bz
  simp only [Interval, Nat.cast_ofNat] at h hx hy hz hyz hxz hxy hb hc hd
  unfold A D L eta
  refine ⟨?_, ?_, ?_⟩ <;> apply lt_of_mul_lt_mul_left _ Log.factor_pos.le
  · linarith only [h.2, hx.1, hy.1, hz.1, hyz.1, hxz.1, hxy.1, hb.2, hc.2, hd.1]
  · linarith only [hb.2, hc.2, hd.1]
  · linarith only [h.1, hyz.2, hxz.2, hxy.2, hb.1, hc.1, hd.2]

/-- The six-token table gives a strict improvement over the target. -/
theorem bound : 3.53915 < exp rate := by
  obtain ⟨budget, pos, lt⟩ := comparison
  refine compare_rate _ _ support.1 support.2 budget pos (by norm_num) ?_
  have h : Log.factor * log 2 = 1099511627776 := by
    rw [Log.factor, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    norm_num [Log.scale]
  apply lt_of_mul_lt_mul_left _ Log.factor_pos.le
  rw [mul_left_comm, mul_left_comm Log.factor (L _), h]
  exact (mul_le_mul_of_nonneg_left target pos.le).trans_lt lt

end F2Corners.Certificate
