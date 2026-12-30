module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-!
# Hypergraph Shannon capacity

A code consists of words of a fixed positive length. If three words read
a weak triple at every position, their indices must all be equal. The
test includes triples with repeated indices. We write Θ for the supremum
of the n-th roots of code sizes over lengths n ≥ 1.

Both lower bounds are strict. Each decimal denotes an exact rational.
-/
noncomputable section
namespace Shannon

/-- A ternary relation on the alphabet, tested separately in each coordinate. -/
abbrev Weak (α : Type) := α → α → α → Prop
variable {α ι : Type} {n : ℕ}

/-- Only diagonal index triples are weak in every coordinate. For a reflexive
relation this forces different indices to give different words. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l

/-- The n-th roots of finite code sizes over all positive lengths n. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- The supremum over all finite code rates. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)
local notation "Θ" => capacity

/-- Zero-sum triples modulo three. A code contains no three distinct
points of an affine line in a vector space over the field of three elements. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

/-- A weak binary triple has zero, one or three ones. For indicator words
of three sets, weakness in every coordinate means equality of all three
pairwise intersections. Repeated indices force the antichain condition. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- Strict lower bound for sunflower capacity. -/
theorem sunflower_record : 1.58627520998283678947690703086481 < Θ S2 := sorry

/-- Strict lower bound for capset capacity. -/
theorem capset_record : 2.24539135 < Θ C3 := sorry

end Shannon
