module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card

/-!
# Progression-free sets over the five-element field

How many vectors in 𝔽₅ⁿ can we choose so that x + z = 2y forces x = y = z?
We give strict lower bounds for the exponential growth rate both in the
whole space and when every coordinate must be nonzero. The same word y
has the midpoint role in every coordinate. The decimals are exact.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- A ternary relation on the letters of a word. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- Three words satisfying the relation coordinatewise must have the same
index. For relations containing the diagonal this implies injectivity. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l

/-- Rates of finite codes of positive length. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- The Shannon capacity of a relation is the supremum of the code rates. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- Three-term progressions in 𝔽₅, including the constant progressions. -/
def P5 : Weak (ZMod 5) := fun x y z => x + z = y + y

/-- The restriction of the same relation to nonzero letters. -/
def P5nz : Weak {x : ZMod 5 // x ≠ 0} := fun x y z => P5 x.val y.val z.val

/-- A strict lower bound for Θ(P₅,₃). -/
theorem f5_3ap_record :
    3.341473276251713614155991730449 < capacity P5 := sorry

/-- The nth root of the largest progression-free set size tends to Θ(P₅,₃). -/
theorem f5_3ap_growth :
    Tendsto (fun n : ℕ => (addRothNumber (Finset.univ : Finset (Fin n → ZMod 5)) : ℝ) ^
      (n⁻¹ : ℝ)) atTop (𝓝 (capacity P5)) := sorry

/-- Progression-free subsets of 𝔽₅ⁿ in every sufficiently large dimension. -/
theorem large_f5_3ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), ThreeAPFree s ∧
      (3.341473276251713614155991730449 : ℝ) ^ n < s.ncard := sorry

/-- The bound from the separate 63-coordinate singleton construction. -/
theorem f5_singleton_bound :
    3.341140289256059186233246475504 < capacity P5 := sorry

/-- A strict lower bound when every letter must be nonzero. -/
theorem f5_nonzero_record :
    3.303563351305440025333591073134649061540551 < capacity P5nz := sorry

/-- The corresponding limit for the nonzero cube. -/
theorem f5_nonzero_growth :
    Tendsto (fun n : ℕ => (addRothNumber
      (Finset.univ.filter fun x : Fin n → ZMod 5 => ∀ i, x i ≠ 0) : ℝ) ^
      (n⁻¹ : ℝ)) atTop (𝓝 (capacity P5nz)) := sorry

/-- Progression-free subsets of the punctured cube in all large dimensions. -/
theorem large_f5_nonzero_3ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), ThreeAPFree s ∧
      (∀ x ∈ s, ∀ i, x i ≠ 0) ∧
      (3.303563351305440025333591073134649061540551 : ℝ) ^ n < s.ncard := sorry

end Shannon
