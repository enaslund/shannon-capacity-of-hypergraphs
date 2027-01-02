module

public import Shannon.Branched.Comparison

@[expose] public section

/-! # Consequences for the initial planes -/

namespace Shannon.Probe
noncomputable section
open MeasureTheory intervalIntegral

variable [regime : Policy] (V : Prices)

lemma bonus_lower {e : ℝ} (he : 0 < e) (hs : e ≤ 1/2) : e*coeff V ≤ bonus V e := by
  unfold bonus
  linarith only [slope V he hs,V.band_value (q := 1+e) (e := e) le_rfl]

lemma joint_credit : 0.0038684 < credit V 0.193 + 0.089^2*coeff V := by
  linarith only [Bin.joint V, saved_le V]

lemma increase :
    credit V 0.193 + (0.194^2-0.193^2)/2 * saved V ≤ credit V 0.194 := by
  rw [Bin.price_credit V (by norm_num : (0.193:ℝ) < 0.194)]
  linarith only [Bin.slope_price V (l := 0.193) (h := 0.194)
    (by norm_num) (by norm_num) (by norm_num)]

theorem ordinary : 0.00274 ≤ credit V 0.194 := by
  linarith only [basic V (x := 0.193) (by norm_num),saved_le V,Bin.joint V,increase V]

theorem combined : 0.0038684 ≤ credit V 0.194 + 0.094^2*coeff V := by
  linarith only [coeff_nonneg V,saved_nonneg V,joint_credit V,increase V]

end
end Shannon.Probe
