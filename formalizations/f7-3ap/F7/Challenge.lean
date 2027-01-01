module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

/-!
# Progression-free sets in 𝔽₇ⁿ

The middle point of a three-term arithmetic progression has the same
role in every coordinate. We bound the exponential growth rate of the
largest progression-free set, and give the consequence for each
sufficiently large dimension. The decimal is an exact rational.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- A ternary relation on letters. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- Three indexed words that are weak in every coordinate have equal indices.
The test includes repeated indices. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l

/-- A code of size M and positive length n contributes the rate M^(1/n). -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- The Shannon capacity of the relation. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- The role-ordered progression relation over the field of seven elements. -/
def P73 : Weak (ZMod 7) := fun x y z => x + z = y + y

/-- Maximum size of a progression-free subset of 𝔽₇ⁿ. -/
def r₇ (n : ℕ) :=
  sSup {k : ℕ | ∃ s : Set (Fin n → ZMod 7), ThreeAPFree s ∧ k = s.ncard}

/-- The ordinary limit of the nth roots of these maxima equals capacity. -/
theorem f7_threeAP_rate :
    Filter.Tendsto (fun n : ℕ => (r₇ n : ℝ) ^ (n⁻¹ : ℝ)) Filter.atTop
      (nhds (capacity P73)) := sorry

/-- The exponential growth rate exceeds 4.455297766253376479077020175065. -/
theorem f7_threeAP_record :
    4.455297766253376479077020175065 < capacity P73 := sorry

/-- The size bound holds in every sufficiently large dimension. -/
theorem large_f7_threeAP_free_sets :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 7),
      ThreeAPFree s ∧ (4.455297766253376479077020175065 : ℝ) ^ n < s.ncard := sorry

end Shannon
