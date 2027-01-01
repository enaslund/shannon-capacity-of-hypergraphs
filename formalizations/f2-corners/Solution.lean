module

public import F2Corners

/-!
# Lower bounds for corner-free sets over the binary field
-/

public section
namespace F2Corners

open Filter Topology

/-- The lower bound of 30 December 2026. -/
theorem corners_bound :
    ∃ X : ℝ, Tendsto (fun n : ℕ => (maxSize n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) ∧
      3.539106292015070537858564828217 < X :=
  ⟨_, growth, lt_trans (by norm_num) Certificate.bound⟩

/-- The six-token construction yields a stronger growth bound. -/
theorem corners_record :
    ∃ X : ℝ, Tendsto (fun n : ℕ => (maxSize n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) ∧
      3.53915 < X :=
  ⟨_, growth, Certificate.bound⟩

/-- Every sufficiently large dimension admits a set of the required size. -/
theorem large_corner_free_sets :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsCornerFree S ∧ (3.53915 : ℝ) ^ n < S.ncard :=
  large (by norm_num) Certificate.bound

end F2Corners
