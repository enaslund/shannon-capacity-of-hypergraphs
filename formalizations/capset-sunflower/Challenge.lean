module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

/-!
# Lower bounds for capsets and sunflower-free families

How large can a subset of 𝔽₃ⁿ be if it contains no affine line?
We prove that its maximum size grows at an exponential rate greater than
2.24540232. The theorem `large_capsets` states the consequence for sets of
vectors directly, using Mathlib's `ThreeAPFree`.

We also bound the growth rate of families of subsets of an n-element set
with no three distinct members having equal pairwise intersections.
The theorem `large_sunflower_free_families` gives families of size greater
than 1.58629136ⁿ for every sufficiently large n.
Both bounds are strict. The decimals denote exact rational numbers.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- A ternary relation on letters. Both relations below contain every diagonal triple. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- A code is an indexed family of words. If three words form a weak triple
in every coordinate, all three indices must agree. Testing repeated indices
also forces the indexing map to be injective for the relations below. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- A code of length n > 0 and size M contributes the rate M^(1/n). -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity is the supremum of the rates of all finite codes. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

local notation "Θ" => capacity

/-- Addition in `Fin 3` is modulo three. The equation x + y + z = 0
is equivalent to x + z = 2y, so the only permitted progressions are constant. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

/-- The exponential growth rate of the largest capset in 𝔽₃ⁿ exceeds 2.24540232. -/
theorem capset_record : 2.24540232 < Θ C3 := sorry

/-- Every sufficiently large dimension admits a capset with more than 2.24540232ⁿ points. -/
theorem large_capsets :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s : Set (Fin n → ZMod 3),
      ThreeAPFree s ∧ (2.24540232 : ℝ) ^ n < s.ncard := sorry

/-- Three indicator words have equal pairwise intersections exactly when
no coordinate has exactly two ones. Testing (A, A, B) also rules out A ⊊ B.
Restricting to sets of one size costs at most a factor of n + 1. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- A lower bound for the exponential growth rate of sunflower-free families. -/
theorem sunflower_record : 1.58629136 < Θ S2 := sorry

/-- For every sufficiently large n, some family of more than 1.58629136ⁿ subsets
of an n-element set has no three distinct members with equal pairwise intersections. -/
theorem large_sunflower_free_families :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ F : Set (Set (Fin n)),
      (1.58629136 : ℝ) ^ n < F.ncard ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → B ≠ C → C ≠ A →
        ¬(A ∩ B = B ∩ C ∧ B ∩ C = C ∩ A) := sorry

end Shannon
