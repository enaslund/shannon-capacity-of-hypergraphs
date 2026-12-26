module
public import Mathlib

@[expose] public section
/-!
# Hypergraph Shannon capacity

Five unconditional results for weak ternary relations. The word length
ranges over all positive integers, and indices in a triple may repeat.
-/
noncomputable section
namespace Shannon

/-- The ternary relation tested in each coordinate. -/
abbrev Weak (α : Type) := α → α → α → Prop
variable {α ι : Type} {n : ℕ}
/-- Only diagonal index triples are weak in every coordinate. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l
/-- The n-th roots of code sizes over all positive lengths n. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}
/-- Supremum of the code rates. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)
local notation "Θ" => capacity

/-- Zero-sum triples modulo three. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0
/-- Binary triples without exactly two ones. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2
/-- All-positive triples or a zero with two equal entries. -/
def Ak (k : ℕ) : Weak (Fin (k+1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- Sunflower capacity is at least three halves. -/
theorem sunflower_lower : 1.5 ≤ Θ S2 := sorry

/-- The seventh power of capset capacity is at least 268. -/
theorem capset_lower : 268 ≤ Θ C3 ^ 7 := sorry

/-- The seven-coordinate construction relates capset and sunflower capacities. -/
theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 := sorry

/-- A square substitution bounds the two-arm capacity from below. -/
theorem admissible_two_lower : 2 + Real.sqrt 2 ≤ Θ (Ak 2) ^ 2 := sorry

/-- The capacity with at least three arms is exactly two. -/
theorem admissible (n : ℕ) (hn : 3 ≤ n) : Θ (Ak n) = 2 := sorry

end Shannon
