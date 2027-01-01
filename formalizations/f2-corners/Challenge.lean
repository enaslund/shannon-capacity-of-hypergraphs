module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.Data.Set.Card

/-!
# Large corner-free sets in binary vector spaces

A corner consists of (x, y), (x + d, y), (x, y + d), with d nonzero.
Both decimals below denote exact rational numbers.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open Filter Topology

/-- The largest cardinality of a corner-free set in 𝔽₂ⁿ × 𝔽₂ⁿ. -/
def maxSize (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)), IsCornerFree S ∧ S.ncard = k}

/-- The lower bound of 30 December 2026. -/
theorem corners_bound :
    ∃ X : ℝ, Tendsto (fun n : ℕ => (maxSize n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) ∧
      3.539106292015070537858564828217 < X := sorry

/-- The six-token construction yields a stronger growth bound. -/
theorem corners_record :
    ∃ X : ℝ, Tendsto (fun n : ℕ => (maxSize n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) ∧
      3.53915 < X := sorry

/-- Every sufficiently large dimension admits a set of the required size. -/
theorem large_corner_free_sets :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsCornerFree S ∧ (3.53915 : ℝ) ^ n < S.ncard := sorry

end F2Corners
