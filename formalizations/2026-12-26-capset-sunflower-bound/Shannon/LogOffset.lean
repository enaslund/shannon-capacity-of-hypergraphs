module

public import Shannon.LogTangent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Changing the reference of a logarithmic estimate

The rational lower bound below agrees with log through degree three
at one. Its derivative differs from the derivative of log by a signed
cube divided by a positive denominator. This permits several evaluation
points in a certificate without tabulating logarithms.
-/

namespace Shannon.Tangent
open Set

noncomputable section

private def gap (x : ℝ) :=
  Real.log x - (x-1)*(5*x+1)/(2*x*(x+2))

private lemma derived {x : ℝ} (hx : 0 < x) :
    HasDerivAt gap ((x-1)^3 / (x^2*(x+2)^2)) x := by
  have h := hasDerivAt_id' x
  have num := (h.sub_const 1).mul ((h.const_mul 5).add_const 1)
  have den := (h.const_mul 2).mul (h.add_const 2)
  have h₀ : 2*x*(x+2) ≠ 0 := by positivity
  convert! (Real.hasDerivAt_log hx.ne').sub (num.div den h₀) using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

private lemma lower {x : ℝ} (hx : 0 < x) : (x-1)*(5*x+1)/(2*x*(x+2)) ≤ Real.log x := by
  have diff : DifferentiableOn ℝ gap (Ioi 0) :=
    fun _ hy => (derived hy).differentiableAt.differentiableWithinAt
  have e : gap 1 = 0 := by simp [gap]
  rw [← sub_nonneg]
  change 0 ≤ gap x
  rw [← e]
  rcases le_total 1 x with h|h
  · have h₀ : Icc 1 x ⊆ Ioi (0:ℝ) := fun _ hy => zero_lt_one.trans_le hy.1
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
      (diff.continuousOn.mono h₀) (diff.mono (interior_subset.trans h₀)) _
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro t ht
    have ht' := interior_subset ht
    have hp : 0 < t := h₀ ht'
    rw [(derived hp).deriv]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht'.1) _) (by positivity)
  · have h₀ : Icc x 1 ⊆ Ioi (0:ℝ) := fun _ hy => hx.trans_le hy.1
    apply antitoneOn_of_deriv_nonpos (convex_Icc x 1)
      (diff.continuousOn.mono h₀) (diff.mono (interior_subset.trans h₀)) _
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro t ht
    have ht' := interior_subset ht
    have hp : 0 < t := h₀ ht'
    rw [(derived hp).deriv,pow_succ]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht'.2)) (by positivity)

lemma logOffset {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a-b)*(5*a+b)/(2*a*(a+2*b)) ≤ Real.log a - Real.log b := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine le_trans (le_of_eq ?_) (lower (div_pos ha hb))
  field_simp

end
end Shannon.Tangent
