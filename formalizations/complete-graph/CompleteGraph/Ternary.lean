module

public import CompleteGraph.Arms.Prices
public import CompleteGraph.Gap
import Mathlib.Algebra.Field.ZMod

/-!
# The cap-set upper bound at three letters

Use the degree-two indicator 1 − (x + y + z)² over the field of three
elements. Every supported monomial has total degree at most two.
The three lists of powers use the same prices and equal shares.
-/

public section
noncomputable section
namespace Shannon.Complete
open Real

namespace Ternary
open Arms

private def coefficient (i j k : Fin 3) : ZMod 3 :=
  if i.val + j.val + k.val = 0 then 1
  else if i.val + j.val + k.val = 2 then
    if i = 2 ∨ j = 2 ∨ k = 2 then -1 else 1
  else 0

private def test : Test (ZMod 3) (Fin 3) Unit where
  a i x := (x.val : ZMod 3) ^ i.val
  b j y := (y.1.val : ZMod 3) ^ j.1.val
  c k z := (z.1.val : ZMod 3) ^ k.1.val
  value i j k := coefficient i j.1 k.1

private theorem fitted : test.Fitted := by
  have e : ∀ x y z, test.form x (y, ()) (z, ()) = if x + y + z = 0 then 1 else 0 := by
    decide +kernel
  constructor
  · rintro x ⟨⟩ ⟨⟩
    rw [e, ite_eq_left (show x + x + x = 0 from C3_diag x), ite_eq_left rfl]
  · rintro x y z ⟨⟩ ⟨⟩ h
    have : ¬C3 x y z := by rw [← K_three]; exact h
    rw [e, ite_eq_right (show x + y + z ≠ 0 from this)]

private def price (t : ℝ) (i : Fin 3) := (i.val : ℝ) * log t - (2 / 3) * log t
private def cost (t : ℝ) := log (1 + t + t^2) - (2 / 3) * log t

private def budget {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Budget test (1 / 3) (1 / 3) (cost t) (cost t) := by
  have small : ∑ i, exp (price t i) ≤ exp (cost t) := by
    simp only [price, cost, exp_sub, exp_nat_mul, exp_log ht,
      exp_log (by positivity : 0 < 1 + t + t^2)]
    rw [Fin.sum_univ_three]
    norm_num [add_div]
  have side : ∑ i : Fin 3 × Unit, exp (price t i.1) ≤ (Fintype.card Unit : ℝ) * exp (cost t) := by
    simpa [Fintype.sum_prod_type] using small
  refine ⟨price t, fun j => price t j.1, fun k => price t k.1, small, side, side, ?_⟩
  intro i j k h
  have deg : i.val + j.1.val + k.1.val ≤ 2 := by
    by_contra! h'
    apply h
    change coefficient i j.1 k.1 = 0
    rw [coefficient, ite_eq_right (by omega), ite_eq_right h'.ne']
  have d : (i.val : ℝ) + j.1.val + k.1.val ≤ 2 := by exact_mod_cast deg
  unfold price
  linarith only [mul_le_mul_of_nonpos_right d (log_nonpos ht.le ht')]

theorem bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    k 3 ≤ (1 + t + t^2) / t ^ ((2 : ℝ) / 3) := by
  have h := (budget ht ht').upper (by norm_num) (by norm_num) (by norm_num)
    fitted (Function.Embedding.refl _)
  refine h.trans_eq ?_
  rw [show (1 / 3 : ℝ) * cost t + 1 / 3 * cost t + 1 / 3 * cost t = cost t by ring,
    cost, exp_sub, exp_log (by positivity), rpow_def_of_pos ht, mul_comm (2 / 3 : ℝ)]

end Ternary

/-- The polynomial-method upper bound in a form with no fractional powers. -/
theorem ternary_cube {t : ℝ} (ht : 0 < t) : k 3 ^ 3 * t ^ 2 ≤ (1 + t + t^2) ^ 3 := by
  rcases le_total t 1 with h|h
  · have u := (le_div_iff₀ (by positivity : 0 < t ^ ((2 : ℝ) / 3))).mp (Ternary.bound ht h)
    have e := pow_le_pow_left₀ (mul_nonneg (k_pos 3).le (by positivity)) u 3
    rw [mul_pow, ← rpow_mul_natCast ht.le] at e
    norm_num [rpow_two] at e
    exact e
  · have u : k 3 * t ≤ 1 + t + t^2 := by
      nlinarith [show k 3 ≤ 3 by simpa using k_le_card 3, sq_nonneg (t - 1)]
    calc
      _ ≤ k 3 ^ 3 * t ^ 3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide)) (pow_nonneg (k_pos 3).le _)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (k_pos 3).le ht.le) u _

/-- Evaluation at t = (√33 − 1)/8 gives the algebraic ceiling. -/
theorem ternary_exact : k 3 ^ 3 ≤ (5589 + 891 * √33) / 512 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have ht : 0 < (√33 - 1) / 8 := by nlinarith [sqrt_nonneg (33 : ℝ)]
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  refine (ternary_cube ht).trans_eq ?_
  rw [show ((√33 - 1) / 8)^2 = (17 - √33) / 32 by linarith]
  linarith only [sq, congrArg (fun x : ℝ => x * √33) sq]

theorem upper_three : k 3 < 2.755104613023633001 := by
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  refine ternary_exact.trans_lt ?_
  have h : √33 < 5.74456264653802866 := by
    rw [sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

end Shannon.Complete
