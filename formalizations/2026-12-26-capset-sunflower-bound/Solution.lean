module
public import Shannon

@[expose] public section
namespace Shannon
local notation "Θ" => capacity

/-- A strict lower bound for the sunflower capacity. -/
theorem sunflower_record : 1.5854705059680133164284897691985347436064 < Θ S2 :=
  Flower.record

/-- A strict lower bound for the capset capacity. -/
theorem capset_record : 2.2442315364859011928714343900240141106912 < Θ C3 :=
  Axial.record

/-- Apply the seven-coordinate construction at the sunflower capacity. -/
theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 :=
  CapFull.transfer _ Adm.sunflower_floor le_rfl

/-- A strict lower bound for the two-arm admissible capacity. -/
theorem admissible_two_record : 1.928068742663274760795450236140 < Θ (Ak 2) :=
  Adm.Partition.record

/-- Three or more nonzero letters suffice to attain capacity two. -/
theorem admissible (n : ℕ) (hn : 3 ≤ n) : Θ (Ak n) = 2 :=
  capacity_Ak_eq_two n hn

/- Elementary bounds used in earlier versions. -/
theorem sunflower_lower : 1.5 ≤ Θ S2 :=
  Adm.sunflower_floor

theorem capset_lower : 268 ≤ Θ C3 ^ 7 :=
  CapFull.elementary

theorem admissible_two_lower : 2 + Real.sqrt 2 ≤ Θ (Ak 2) ^ 2 :=
  Adm.square_floor

end Shannon
