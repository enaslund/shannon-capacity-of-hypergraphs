module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
/-!
# Hypergraph Shannon capacity

A code avoids nondiagonal weak triples in a power of the alphabet.
The three indices in a triple may repeat. Write Θ for Shannon capacity.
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

/-- Zero-sum triples modulo three. Codes are capsets. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

/-- Binary triples without exactly two ones. Codes are sunflower-free antichains. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- The admissible relation on zero and k positive letters. A triple is weak
if all entries are positive or one entry is zero and the other two agree. -/
def Ak (k : ℕ) : Weak (Fin (k+1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- Strict lower bound for sunflower capacity. -/
theorem sunflower_record : 1.583327504033067762 < Θ S2 := sorry

/-- Strict lower bound for capset capacity. -/
theorem capset_record : 2.244056151501889891 < Θ C3 := sorry

/-- The seven-coordinate construction relates capset and sunflower capacities. -/
theorem capset_transfer : 192 * Θ S2 - 32 + 6 / (Θ S2 - 1) ≤ Θ C3 ^ 7 := sorry

/-- Strict lower bound for two-arm admissible sets. -/
theorem admissible_two_record : 1.92670555070096 < Θ (Ak 2) := sorry

/-- The capacity with at least three arms is exactly two. -/
theorem admissible (n : ℕ) (hn : 3 ≤ n) : Θ (Ak n) = 2 := sorry

end Shannon
