module
public import Shannon

@[expose] public section
namespace Shannon
local notation "Θ" => capacity

theorem sunflower_record : 1.583327504033067762 < Θ S2 :=
  Flower.record

theorem capset_record : 2.244056151501889891 < Θ C3 :=
  Axial.record

theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 :=
  CapFull.transfer _ Adm.sunflower_floor le_rfl

theorem admissible_two_record : 1.92670555070096 < Θ (Ak 2) :=
  Adm.Partition.record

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
