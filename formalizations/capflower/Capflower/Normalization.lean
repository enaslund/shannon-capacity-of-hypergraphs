module

public import Capflower.Cube

@[expose] public section

/-!
# Normalizing the cube

Write c and g for the values of CF and C₃ in one valuation. If c ≤ 1/d,
the weighted cube implies S(2d², gd³) ≤ 1. Taking d affine in 1/g
keeps the two coordinates positive sums of monomials.
-/

noncomputable section
namespace Shannon.Capflower
open Tensor Target

variable {T : Graph} (V : Global T)

theorem normalize {d : ℝ} (hd : 0 < d) (h : d * V.val cf ≤ 1) :
    S V (2 * d^2) (V.val cap * d^3) ≤ 1 := by
  let c := V.val cf
  let g := V.val cap
  have hc : 0 < c := V.pos cf
  have hg : 0 < g := V.pos cap
  have e : S V (2 * c) g ≤ c^3 := cube V
  have t : d ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; exact h
  let r := (c⁻¹)^3
  have hr : 0 < r := by unfold r; positivity
  calc
    _ ≤ r * S V (2 * c) g := by
      rw [S,S,← ordered.scale V _ hr.le]
      apply ordered.mono V
      · intro i
        fin_cases i <;> simp <;> positivity
      intro i
      fin_cases i
      · change 2*d^2 ≤ (c⁻¹)^3*(2*c)
        rw [show (c⁻¹)^3*(2*c) = 2*(c⁻¹)^2 by field_simp]
        gcongr
      · change g*d^3 ≤ (c⁻¹)^3*g
        rw [mul_comm _ g]
        gcongr
    _ ≤ r * c^3 := mul_le_mul_of_nonneg_left e hr.le
    _ = 1 := by rw [show r = (c⁻¹)^3 by rfl, ← mul_pow,inv_mul_cancel₀ hc.ne',one_pow]

end Shannon.Capflower
