module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

/-!
# Progression-free sets over the field of eleven elements

The midpoint of a progression occupies the same role in every coordinate.
We give a strict lower bound for the Shannon capacity of this relation and
state its consequence for sets of vectors using Mathlib's `ThreeAPFree`.
The decimal denotes an exact rational.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- A ternary relation on the alphabet. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- An indexed family of words. Only triples with identical indices can
satisfy the relation in every coordinate. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- Rates of finite codes, over all positive word lengths. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity is the supremum of the code rates. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- The three-term progression relation on 𝔽₁₁ with midpoint y. -/
def P11 : Weak (ZMod 11) := fun x y z => x + z = y + y

/-- All sizes of progression-free subsets of 𝔽₁₁ⁿ. -/
def f11Sizes (n : ℕ) : Set ℕ :=
  {k | ∃ s : Set (Fin n → ZMod 11), ThreeAPFree s ∧ k = s.ncard}

/-- A strict lower bound for the exponential growth rate in 𝔽₁₁ⁿ. -/
theorem f11_record : 6.721941038178462830506515669704 < capacity P11 := sorry

/-- The largest progression-free set gives the same rate in the limit. -/
theorem f11_rate_tendsto :
    Filter.Tendsto (fun n => (↑(sSup (f11Sizes n)) : ℝ) ^ (n⁻¹ : ℝ))
      Filter.atTop (nhds (capacity P11)) := sorry

/-- All sufficiently large dimensions admit sets of this size with
no nonconstant three-term arithmetic progression. -/
theorem large_f11_three_ap_free :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 11),
      ThreeAPFree s ∧ (6.721941038178462830506515669704 : ℝ) ^ n < s.ncard := sorry

end Shannon
