module

public import Shannon.PrimeLimits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # A rational enclosure of the limiting slice-rank constant

Integrating a tangent line to the exponential gives an affine
minorant of the limiting objective. Its slope at the chosen
parameter is positive and less than 10⁻¹¹.
-/

namespace Shannon
open Real
noncomputable section

private lemma tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    JlimitTerm x + (z-x) * (((x-1)*exp x+(2*x+1)*exp (-2*x))/(3*x^2)) ≤
      JlimitTerm z := by
  let F (t : ℝ) := exp (t*z)/z - exp (t*x)/x - (z-x)*((t*x-1)*exp (t*x))/x^2
  have hm : Monotone F := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t =>
      exp (t*z) - exp (t*x) - (z-x)*t*exp (t*x))
    · intro t
      have a := (hasDerivAt_id' t).mul_const z
      have b := (hasDerivAt_id' t).mul_const x
      convert ((a.exp.div_const z).sub (b.exp.div_const x)).sub
        ((((b.sub_const 1).mul b.exp).const_mul (z-x)).div_const (x^2)) using 1
      field_simp
      ring
    intro t
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (t*z-t*x)) (exp_pos (t*x)).le
    rw [← exp_add,sub_add_cancel] at h
    change 0 ≤ exp (t*z) - exp (t*x) - (z-x)*t*exp (t*x)
    linarith
  have h := hm (by norm_num : (-2:ℝ) ≤ 1)
  simp only [F,one_mul] at h
  unfold JlimitTerm
  field_simp at h ⊢
  linarith

private def x : ℝ := 0.71637526664

set_option maxHeartbeats 1200000 in
private lemma estimate : 2.046999918039 ≤ exp x ∧ exp x ≤ 2.046999918040 := by
  have h := abs_sub_le_iff.mp (exp_bound (x := x) (by norm_num [x]) (n := 16) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,x] at h
  unfold x
  constructor <;> linarith

theorem Jinf_estimate : 0.8414343723 ≤ Jinf ∧ Jinf < 0.8414343724 := by
  have hp : 0 < x := by norm_num [x]
  obtain ⟨h₁,h₂⟩ := estimate
  have e : exp (-2*x) = (exp x * exp x)⁻¹ := by rw [neg_mul,exp_neg,two_mul,exp_add]
  have h₃ : 0.238651599497 ≤ exp (-2*x) := by
    rw [e,← one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_self_le_mul_self (exp_pos _).le h₂
    linarith
  have h₄ : exp (-2*x) ≤ 0.238651599498 := by
    rw [e,← one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_self_le_mul_self (by norm_num) h₁
    linarith
  let b := ((x-1)*exp x+(2*x+1)*exp (-2*x))/(3*x^2)
  have hb : 0 ≤ b := by
    apply div_nonneg _ (by positivity)
    unfold x at *
    linarith only [h₂,h₃]
  constructor
  · apply le_ciInf
    intro z
    refine le_trans ?_ (tangent hp z.property)
    apply le_trans (b := JlimitTerm x - x*b)
    · unfold JlimitTerm b
      field_simp
      unfold x at *
      linarith only [h₁,h₄]
    change _ ≤ JlimitTerm x + ((z:ℝ)-x)*b
    linarith only [mul_nonneg z.property.le hb]
  refine (Jinf_le hp).trans_lt ?_
  apply (div_lt_iff₀ (by positivity : 0 < 3*x)).mpr
  unfold x at *
  linarith only [h₂,h₃]

end
end Shannon
