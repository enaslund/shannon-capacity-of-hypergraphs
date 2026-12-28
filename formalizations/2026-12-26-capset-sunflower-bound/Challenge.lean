module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-!
# Hypergraph Shannon capacity

A code consists of words of a fixed positive length. If three words read
a weak triple at every position, their indices must all be equal. The
test includes triples with repeated indices. We write Θ for the supremum
of the n-th roots of code sizes over lengths n ≥ 1.

The three decimal lower bounds are strict and the decimals represent
exact rational numbers. The transfer inequality relates the capset and
sunflower capacities. The last theorem treats all admissible alphabets
with at least three nonzero letters.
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

/-- The admissible relation on zero and k positive letters. Triples of
positive letters are weak. If an entry is zero, the triple is weak exactly
when the other two entries agree. -/
def Ak (k : ℕ) : Weak (Fin (k+1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- Strict lower bound for sunflower capacity. -/
theorem sunflower_record : 1.5854705059680133164284897691985347436064 < Θ S2 := sorry

/-- Strict lower bound for capset capacity. -/
theorem capset_record : 2.2442315364859011928714343900240141106912 < Θ C3 := sorry

/-- The seven-coordinate construction relates capset and sunflower capacities. -/
theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 := sorry

/-- Strict lower bound for two-arm admissible sets. -/
theorem admissible_two_record : 1.928068742663274760795450236140 < Θ (Ak 2) := sorry

/-- The capacity with at least three arms is exactly two. -/
theorem admissible (n : ℕ) (hn : 3 ≤ n) : Θ (Ak n) = 2 := sorry

end Shannon
