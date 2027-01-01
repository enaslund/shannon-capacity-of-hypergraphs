module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Corner-free sets over the field with three elements

A corner has vertices (x,y), (x+d,y), (x,y+d) with d a nonzero vector.
We bound the limiting exponential growth rate of the largest set that
avoids these configurations. The decimal in each statement is exact.
-/

@[expose] public section
namespace Shannon.TernaryCorner
open Filter Topology

abbrev Trit := ZMod 3

/-- All three vertices belong to the set only for the zero step. -/
def CornerFree {n : ℕ} (s : Finset ((Fin n → Trit) × (Fin n → Trit))) : Prop :=
  ∀ x y d, (x,y) ∈ s → (x+d,y) ∈ s → (x,y+d) ∈ s → d = 0

/-- The maximum number of points in dimension n. -/
noncomputable def r (n : ℕ) : ℕ :=
  sSup {m | ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)), CornerFree s ∧ s.card = m}

/-- The growth rate exceeds the bound from the ordered-column construction. -/
theorem corner_record :
    ∃ X : ℝ, 7.7945842860320 < X ∧
      Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) := sorry

/-- Every sufficiently large dimension admits a corner-free set of the stated size. -/
theorem large_corner_free_sets :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)),
      CornerFree s ∧ (7.7945842860320 : ℝ)^n < s.card := sorry

/-- The three-position construction gives a further improvement. -/
theorem corner_record_improved :
    ∃ X : ℝ, 7.7945850428046 < X ∧
      Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) := sorry

end Shannon.TernaryCorner
