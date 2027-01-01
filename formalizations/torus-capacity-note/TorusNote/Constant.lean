module

public import TorusNote.Finite
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
## A certificate for the ten displayed decimal places

The objective is the average of exp(tz) over -2 ≤ t ≤ 1. Integrating
a supporting line for the exponential gives a global lower bound from
one rational point just to the right of the minimizer. Evaluating at
that same point gives the upper bound.
-/

noncomputable section
namespace TorusNote
open Real Shannon MeasureTheory intervalIntegral

private def slopeNum (x : ℝ) := (x-1)*exp x + (2*x+1)*exp (-2*x)

private lemma tangent {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    JlimitTerm x + (z-x)*slopeNum x / (3*x^2) ≤ JlimitTerm z := by
  let f (t : ℝ) := exp (t*x) * (t*(z-x)+1)
  let F (t : ℝ) := exp (t*x) * (x + (z-x)*(t*x-1)) / x^2
  have hd (t : ℝ) : HasDerivAt F (f t) t := by
    have h := (hasDerivAt_id' t).mul_const x
    have hp := (h.exp.mul (((h.sub_const 1).const_mul (z-x)).const_add x)).div_const (x^2)
    convert hp using 1
    unfold f
    field_simp
    ring
  have hi : IntervalIntegrable f volume (-2) 1 :=
    (show Continuous f by unfold f; fun_prop).intervalIntegrable _ _
  have hl : ∀ t : ℝ, f t ≤ exp (t*z) := by
    apply fun t => (mul_le_mul_of_nonneg_left (add_one_le_exp (t*(z-x))) (exp_pos (t*x)).le).trans_eq ?_
    rw [← exp_add,show t*x+t*(z-x) = t*z by ring]
  have hint := integral_mono_on (f := f) (g := fun t => exp (t*z)) (by norm_num) hi
    ((show Continuous (fun t => exp (t*z)) by fun_prop).intervalIntegrable _ _) (fun t _ => hl t)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi,integral_comp_mul_right exp hz.ne',
    integral_exp,smul_eq_mul,one_mul] at hint
  calc
    _ = (F 1 - F (-2)) / 3 := by
      unfold JlimitTerm slopeNum F
      rw [one_mul]
      field_simp
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right hint (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by unfold JlimitTerm; field_simp)

private lemma lower_certificate {x : ℝ} (hx : 0 < x) (hd : 0 ≤ slopeNum x) :
    (exp x - exp (-2*x) - slopeNum x) / (3*x) ≤ Jinf := by
  apply le_ciInf
  rintro ⟨z,hz⟩
  change 0 < z at hz
  apply le_trans _ (tangent hx hz)
  rw [JlimitTerm]
  field_simp
  nlinarith [mul_nonneg hz.le hd]

private def trial : ℝ := 0.71637526664

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma exp_trial :
    2.04699991803985 ≤ exp trial ∧ exp trial ≤ 2.04699991803986 := by
  have h := Real.exp_bound (x := trial) (by norm_num [trial]) (n := 16) (by decide)
  rw [abs_le] at h
  norm_num [trial,Finset.sum_range_succ,Nat.factorial] at h ⊢
  constructor <;> linarith

private lemma exp_neg_trial :
    0.23865159949737 ≤ exp (-2*trial) ∧ exp (-2*trial) ≤ 0.23865159949739 := by
  have h₁ := pow_le_pow_left₀ (by norm_num) exp_trial.1 2
  have h₂ := pow_le_pow_left₀ (exp_pos _).le exp_trial.2 2
  rw [neg_mul,exp_neg,two_mul,exp_add,← sq]
  constructor
  · rw [le_inv_comm₀ (by positivity)] <;> nlinarith
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith

theorem Jinf_digits : 0.8414343723 < Jinf ∧ Jinf < 0.8414343724 := by
  have hx : 0 < trial := by norm_num [trial]
  obtain ⟨h₁,h₂⟩ := exp_trial
  obtain ⟨h₃,h₄⟩ := exp_neg_trial
  have hd : 0 ≤ slopeNum trial := by
    unfold slopeNum trial at *
    linarith
  constructor
  · apply lt_of_lt_of_le _ (lower_certificate hx hd)
    rw [lt_div_iff₀ (by positivity)]
    unfold slopeNum trial at *
    linarith
  · apply lt_of_le_of_lt (Jinf_le hx)
    rw [JlimitTerm,div_lt_iff₀ (by positivity)]
    unfold trial at *
    linarith

end TorusNote
