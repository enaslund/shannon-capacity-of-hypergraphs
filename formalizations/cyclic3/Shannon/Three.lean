module

public import Shannon.Arms

/-!
# The three-arm identity

At a minimum on the unit segment, the square inequality forces equality
with the sum. No assumption on the target of the valuation is needed.
-/

@[expose] public section
namespace Shannon.Valuation

theorem three_identity (V : Valuation) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    V.three x y = x + y := by
  have G := V.three_gauge
  have hcont : Continuous (fun t => V.three t (1-t)) :=
    G.continuous continuous_id (continuous_const.sub continuous_id)
  obtain ⟨a, ⟨ha, hu⟩, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  let b := 1 - a
  have hb : 0 ≤ b := sub_nonneg.mpr hu
  let r := V.three a b
  have h₁ : a ≤ r := G.left _ _
  have h₂ : b ≤ r := G.right _ _
  have hab : a + b = 1 := by unfold b; ring
  have hr : 0 < r := by linarith only [h₁, h₂, hab]
  have low (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : r * (u+v) ≤ V.three u v := by
    rcases (add_nonneg hu hv).eq_or_lt with h|h
    · rw [← h, mul_zero]; exact hu.trans (G.left _ _)
    have h' : r ≤ V.three (u / (u+v)) (1 - u / (u+v)) :=
      hmin ⟨div_nonneg hu h.le, (div_le_one h).mpr (by linarith)⟩
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left h' h.le).trans_eq ?_
    rw [← G.scale h.le, mul_div_cancel₀ _ h.ne', mul_sub, mul_one,
      mul_div_cancel₀ _ h.ne', add_sub_cancel_left]
  suffices he : 1 ≤ r by
    exact le_antisymm (G.upper hx hy) ((le_mul_of_one_le_left (add_nonneg hx hy) he).trans
      (low x y hx hy))
  by_contra! h
  have ha' : 0 < a := by linarith only [h, h₂, hab]
  have hi := low (2*a*b) (b^2) (by positivity) (by positivity)
  have hn := (G.left (2*a*b) (b^2))
  have ht : 0 ≤ V.three (2*a*b) (b^2) := le_trans (by positivity) hn
  have step : r * (a^2 + r * (2*a*b + b^2)) ≤ r^2 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hr.le).trans
      ((low _ _ (sq_nonneg a) ht).trans (V.three_square ha hb))
  have e : 2*a*b + b^2 = 1 - a^2 := by nlinarith only [congrArg (· ^ 2) hab]
  rw [e] at step
  linarith only [step, mul_pos (mul_pos hr (sub_pos.mpr h)) (pow_pos ha' 2)]

end Shannon.Valuation
