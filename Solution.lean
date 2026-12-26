module
public import Shannon

@[expose] public section
namespace Shannon
local notation "Θ" => capacity

theorem sunflower_lower : 1.5 ≤ Θ S2 :=
  Adm.sunflower_floor

theorem capset_lower : 268 ≤ Θ C3 ^ 7 :=
  CapFull.elementary

theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 :=
  CapFull.transfer _ Adm.sunflower_floor le_rfl

theorem admissible_two_lower : 2 + Real.sqrt 2 ≤ Θ (Ak 2) ^ 2 :=
  Adm.square_floor

theorem admissible (n : ℕ) (hn : 3 ≤ n) : Θ (Ak n) = 2 :=
  capacity_Ak_eq_two n hn

end Shannon
