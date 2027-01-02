module

public import Shannon.Coefficient

@[expose] public section

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral
variable [regime : Policy] (V : Prices)

def bonus (e : ℝ) := 2*V.pay full (band 0 (1+e))-1

lemma bonus_mono : Monotone (bonus V) := by
  intro a b h
  unfold bonus
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply V.pay_mono (band_open _ _).measurableSet (band_open _ _).measurableSet
  exact image_mono (Ioo_subset_Ioo le_rfl (by linarith))

def credit (x : ℝ) := ∫ t in (0:ℝ)..x, bonus V t

lemma basic {x} (hx : x ∈ Icc (0:ℝ) (1/2)) : x^2/2 * coeff V ≤ credit V x := by
  have h (t) (ht : t ∈ Ioo (0:ℝ) x) : t*coeff V ≤ bonus V t := by
    unfold bonus
    linarith only [slope V ht.1 (ht.2.le.trans hx.2), V.band_value (q := 1+t) (e := t) le_rfl]
  have hh := integral_mono_on_of_le_Ioo (μ := volume) hx.1 (intervalIntegrable_id.mul_const _)
    (bonus_mono V).intervalIntegrable h
  rw [intervalIntegral.integral_mul_const,integral_id,zero_pow (by decide),sub_zero] at hh
  exact hh

lemma fallback {x} (hx : x ∈ Icc (0:ℝ) 0.4) : 0.091*x^2/2 ≤ credit V x := by
  have h (t) (ht : t ∈ Ioo (0:ℝ) x) : 0.091*t ≤ bonus V t := by
    unfold bonus
    linarith only [Mix.gain ht.1 (ht.2.le.trans hx.2) V, V.band_value (q := 1+t) (e := t) le_rfl]
  have hh := integral_mono_on_of_le_Ioo (μ := volume) hx.1 (intervalIntegrable_id.const_mul _)
    (bonus_mono V).intervalIntegrable h
  rw [intervalIntegral.integral_const_mul,integral_id,zero_pow (by decide),sub_zero,←mul_div_assoc] at hh
  exact hh

end
end Shannon.Probe
