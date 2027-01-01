module

public import Capflower.Comparisons

@[expose] public section

/-!
# Capacity inequalities

For the lower bounds on CF choose the valuation attaining Θ(CF).
The parabolic bound goes in the opposite direction, so there we choose
the valuation attaining Θ(C₃).
-/

namespace Shannon
open Capflower Target Tensor
local notation "Θ" => capacity

/-- The binary restriction of CF is the sunflower relation. -/
theorem sunflower_le_capflower : Θ S2 ≤ Θ CF := by
  obtain ⟨V⟩ := global_exists cf
  exact ((sun_le V).trans (restriction V)).trans_eq (exact_cf V)

/-- Four independent words over each of the three labels. -/
theorem capflower_four : 4 ≤ Θ CF ^ 3 := by
  obtain ⟨V⟩ := global_exists cf
  rw [← exact_cf V]
  exact four V

/-- The reflected line in two capflower coordinates. -/
theorem capset_le_capflower_sq : Θ C3 ≤ Θ CF ^ 2 := by
  obtain ⟨V⟩ := global_exists cf
  rw [← exact_cf V]
  exact (cap_le V).trans (reflected V)

/-- The parabolic lift from capflower codes to capsets. -/
theorem capflower_parabola : 3 * Θ CF ≤ Θ C3 ^ 2 := by
  obtain ⟨V⟩ := global_exists cap
  rw [← exact_cap V]
  exact (mul_le_mul_of_nonneg_left (V.dominate cf fun _ => rfl)
    (by norm_num : (0:ℝ) ≤ 3)).trans (Capflower.lift V)

/-- The nine-word cube with only unweighted capacities on the right. -/
theorem capflower_cubic :
    Θ C3 + 2 * Θ CF * (Θ S2 - 1) ≤ Θ CF ^ 3 := by
  obtain ⟨V⟩ := global_exists cf
  rw [← exact_cf V]
  exact (add_le_add (cap_le V) (mul_le_mul_of_nonneg_left
    (sub_le_sub (sun_le V) le_rfl) (mul_nonneg (by norm_num) (V.pos cf).le))).trans
    (cubic V)

end Shannon
