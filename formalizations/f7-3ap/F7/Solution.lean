module

public import F7.Schedule

/-!
# Progression-free sets over the field of seven elements

A capacity at most the stated number would give a market via the
simultaneous valuation. The twenty balanced tests exclude every market.
-/

@[expose] public section
namespace Shannon
open Tensor
open Seven (tests target δ numerator scale no_market δ_pos)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
private theorem certificate : Seven.Balance.valid (Seven.Balance.ledger tests) := by
  decide +kernel

/-- The exponential growth rate exceeds 4.455297766253376479077020175065. -/
theorem f7_threeAP_record :
    4.455297766253376479077020175065 < capacity P73 := by
  obtain ⟨V⟩ := global_exists target
  have exactValue : V.val target = capacity P73 := V.exact_unweighted (fun _ => rfl)
  have small : δ * 4.455297766253376479077020175065 < 1 := by
    norm_num [δ, numerator, scale]
  by_contra! upper
  exact no_market certificate ⟨V, exactValue.symm ▸
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper δ_pos.le) small⟩

/-- The size bound holds in every sufficiently large dimension. -/
theorem large_f7_threeAP_free_sets :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 7),
      ThreeAPFree s ∧ (4.455297766253376479077020175065 : ℝ) ^ n < s.ncard :=
  eventually_large_P73 (by norm_num) f7_threeAP_record

end Shannon
