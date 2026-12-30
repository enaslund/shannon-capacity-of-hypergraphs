module
public import Shannon

@[expose] public section
namespace Shannon
local notation "Θ" => capacity

/-- A strict lower bound for the sunflower capacity. -/
theorem sunflower_record : 1.58627520998283678947690703086481 < Θ S2 :=
  Flower.record

/-- A strict lower bound for the capset capacity. -/
theorem capset_record : 2.24539135 < Θ C3 :=
  Axial.record

end Shannon
