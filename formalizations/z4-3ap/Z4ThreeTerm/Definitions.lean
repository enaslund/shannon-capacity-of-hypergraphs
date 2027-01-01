module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Z4ThreeTerm

/-- In a progression with distinct endpoints, the midpoint differs from both.
Equal endpoints are allowed, even when the midpoint differs from them. -/
def Free {n : ℕ} (s : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + z = y + y → x = z

/-- Maximum size of a set in dimension n with no three distinct terms in progression. -/
noncomputable def r (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = k}

/-- The supremum of the rates in positive dimensions. -/
noncomputable def T : ℝ :=
  sSup {t | ∃ n : ℕ, 0 < n ∧ t = (r n : ℝ) ^ (n⁻¹ : ℝ)}

end Z4ThreeTerm
