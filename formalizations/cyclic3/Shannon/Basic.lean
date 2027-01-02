module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ternary codes and weighted alphabets

All three slots of a reading may be filled independently, even when
the same vertex occurs in more than one block.
-/

@[expose] public section
noncomputable section
namespace Shannon
open scoped NNReal

/-- The triples that can be read in one coordinate. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- Every coordinatewise weak reading has constant indices. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- All positive block lengths are allowed. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- In addition to diagonals, the permutations of 001, 112 and 220 are weak. -/
def Cyclic3 : Weak (Fin 3) := fun a b c => (a = b ∧ b = c) ∨ (a + b + c).val = 1

/-- A zero in a weak triple forces the other two entries to agree. -/
def Ak (k : ℕ) : Weak (Fin (k + 1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- A finite reflexive ternary relation with nonnegative letter weights. -/
structure Weighted where
  Letter : Type
  [finite : Fintype Letter]
  H : Weak Letter
  diag : ∀ x, H x x x
  mass : Letter → ℝ≥0

attribute [instance] Weighted.finite

namespace Weighted

def prod (X Y : Weighted) : Weighted where
  Letter := X.Letter × Y.Letter
  H x y z := X.H x.1 y.1 z.1 ∧ Y.H x.2 y.2 z.2
  diag _ := ⟨X.diag _, Y.diag _⟩
  mass x := X.mass x.1 * Y.mass x.2

/-- Disjoint union has no mixed triples. -/
def sum (X Y : Weighted) : Weighted where
  Letter := X.Letter ⊕ Y.Letter
  H
    | .inl x, .inl y, .inl z => X.H x y z
    | .inr x, .inr y, .inr z => Y.H x y z
    | _, _, _ => False
  diag
    | .inl x => X.diag x
    | .inr x => Y.diag x
  mass := Sum.elim X.mass Y.mass

/-- A word's weight is the product of its letter weights. -/
def rates (G : Weighted) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → G.Letter),
    IsCode G.H w ∧ r = (∑ i, ∏ j, (G.mass (w i j) : ℝ)) ^ (n⁻¹ : ℝ)}

def capacity (G : Weighted) : ℝ := sSup G.rates

end Weighted

/-- Blocks can overlap. Every assignment of a weak triple to three blocks
must give weak labels. Each individual block reflects weak triples. -/
structure Projection (P Q : Weighted) (B : Q.Letter → Weighted) where
  map : ∀ i, (B i).Letter → P.Letter
  projects : ∀ i j k x y z, P.H (map i x) (map j y) (map k z) → Q.H i j k
  within : ∀ i x y z, P.H (map i x) (map i y) (map i z) → (B i).H x y z
  weights : ∀ i x, P.mass (map i x) = (B i).mass x

/-- A common valuation, including the block inequality for empty blocks
and zero weights. -/
structure Valuation where
  val : Weighted → ℝ
  nonneg : ∀ G, 0 ≤ val G
  upper : ∀ G, val G ≤ ∑ x, (G.mass x : ℝ)
  dominates : ∀ G, G.capacity ≤ val G
  multiply : ∀ G H, val (G.prod H) = val G * val H
  additive : ∀ G H, val (G.sum H) = val G + val H
  quotient : ∀ {P Q : Weighted} {B : Q.Letter → Weighted}, Projection P Q B →
    (∀ i, (Q.mass i : ℝ) ≤ val (B i)) → val Q ≤ val P

end Shannon
