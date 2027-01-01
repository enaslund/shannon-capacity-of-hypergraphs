module

public import Capflower.Comparisons

@[expose] public section

/-!
# Twelve words in the fourth power

The first block is indexed by two capset letters and the second by one.
Both are unions of lines in the direction (1,1,1,−1). Every mixed weak
triple meets the first block twice.
-/

noncomputable section
namespace Shannon
open Tensor Target Signed
local notation "Θ" => capacity

namespace Capflower

private def twelve : Weighted.Reading (pair true (product cap cap) cap).val
    (product cf (product cf (product cf cf))).val where
  word := (Sum.elim (fun (t,z) =>
    let a : Fin 3 := if t = 1 then 1 else 0
    (z + a + t, z + a, z + a - t - 1, -z + a)) (fun z => (z,z,z,-z)) :
      (Fin 3 × Fin 3) ⊕ Fin 3 → Fin 3 × Fin 3 × Fin 3 × Fin 3)
  projects := by
    change ∀ i j k : (Fin 3 × Fin 3) ⊕ Fin 3, _
    simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, Signed.product, Signed.pair, Weighted.prod,
      Weighted.pair, cf, cap, ternary, Model.graph, C3, CF]
    split_ands <;> decide +kernel
  weights := by
    rintro (⟨t,z⟩ | z)
    · change (1 : NNReal) * (1 * (1 * 1)) = cap.val.mass t * cap.val.mass z
      simp [cap_mass]
    · change (1 : NNReal) * (1 * (1 * 1)) = cap.val.mass z
      simp [cap_mass]

theorem quartic {T : Graph} (V : Global T) {g : ℝ} (hg : 0 < g) (h : g ≤ V.val cap) :
    S V (g^2) g ≤ V.val cf ^ 4 := by
  have hh : g^2 ≤ V.val (product cap cap) := by
    rw [V.multiply cap cap _ rfl, ← pow_two]
    exact pow_le_pow_left₀ hg.le h _
  refine (ordered_blocks V twelve (pow_pos hg 2) hg hh h).trans_eq ?_
  rw [V.multiply cf (product cf (product cf cf)) _ rfl,
    V.multiply cf (product cf cf) (product cf (product cf cf)) rfl,
    V.multiply cf cf (product cf cf) rfl]
  ring

end Capflower

open Capflower

/-- Two capset coordinates in the larger block of the twelve-word construction. -/
theorem capflower_quartic :
    Θ C3 + Θ C3 ^ 2 * (Θ S2 - 1) ≤ Θ CF ^ 4 := by
  obtain ⟨V⟩ := global_exists cf
  rw [← exact_cf V]
  have h := one_le_capacity C3_diag
  have hp := zero_lt_one.trans_le h
  have hf := fill V hp.le (show Θ C3 ≤ Θ C3 ^ 2 by nlinarith)
  have hs := mul_le_mul_of_nonneg_left (sun_le V) (sq_nonneg (Θ C3))
  linarith only [hf,hs,quartic V hp (cap_le V)]

end Shannon
