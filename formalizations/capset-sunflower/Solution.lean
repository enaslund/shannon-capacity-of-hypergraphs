module

public import Shannon

public section
namespace Shannon

local notation "Θ" => capacity

/-- The exponential growth rate of the largest capset in 𝔽₃ⁿ exceeds 2.24540232. -/
theorem capset_record : 2.24540232 < Θ C3 :=
  Axial.record

/-- Every sufficiently large dimension admits a capset with more than 2.24540232ⁿ points. -/
theorem large_capsets :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 3),
      ThreeAPFree s ∧ (2.24540232 : ℝ) ^ n < s.ncard :=
  eventually_large_capsets (by norm_num) capset_record

/-- A lower bound for the exponential growth rate of sunflower-free families. -/
theorem sunflower_record : 1.58629136 < Θ S2 :=
  Flower.record

/-- For every sufficiently large n, some family of more than 1.58629136ⁿ subsets
of an n-element set has no three distinct members with equal pairwise intersections. -/
theorem large_sunflower_free_families :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ F : Set (Set (Fin n)),
      (1.58629136 : ℝ) ^ n < F.ncard ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → B ≠ C → C ≠ A →
        ¬(A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A) :=
  eventually_large_sunflower_free_families (by norm_num) sunflower_record

end Shannon
