module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.LiminfLimsup

/-!
# Binary sunflower capacities

A bit records membership in the set. In particular the price of a zero
is the first argument of the weight. Code tests allow repeated rows.
-/

@[expose] public section
noncomputable section
namespace Shannon

abbrev Word (n : ℕ) := Fin n → Bool

/-- A column of a weak k-sunflower has zero, one or k ones. -/
def SF (k : ℕ) (x : Fin k → Bool) : Prop :=
  (∀ i, x i = true) ∨ (∀ i, x i = false) ∨ ∃ a, ∀ i, x i = decide (i = a)

/-- The only weak k-tuples in a code are constant. -/
def SFCode {n : ℕ} (k : ℕ) (A : Finset (Word n)) : Prop :=
  ∀ x : Fin k → Word n, (∀ i, x i ∈ A) →
    (∀ j, SF k (fun i => x i j)) → ∀ i l, x i = x l

/-- The Shannon capacity of the binary k-sunflower hypergraph. -/
def thetaSF (k : ℕ) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ A : Finset (Word n), SFCode k A ∧
    r = (A.card : ℝ) ^ (n⁻¹ : ℝ)}

/-- In a fractional reading the rows have arbitrary positive masses of
total k. Outside the common core the mass of ones is at most one. -/
def FractionalCode {n : ℕ} (k : ℕ) (A : Finset (Word n)) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (x : ι → Word n) (μ : ι → ℝ),
    (∀ i ∈ s, x i ∈ A) → (∀ i ∈ s, 0 < μ i) → (∑ i ∈ s, μ i) = k →
    (∀ j, (∀ i ∈ s, x i j = true) ∨ (∑ i ∈ s, if x i j then μ i else 0) ≤ 1) →
    ∀ i ∈ s, ∀ l ∈ s, x i = x l

/-- Sum of product weights, with prices u for zero and v for one. -/
def binaryWeight {n : ℕ} (u v : ℝ) (A : Finset (Word n)) : ℝ :=
  ∑ x ∈ A, ∏ j, if x j then v else u

/-- Weighted capacity with the fractional exclusion condition. -/
def fracSF (k : ℕ) (u v : ℝ) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ A : Finset (Word n), FractionalCode k A ∧
    r = binaryWeight u v A ^ (n⁻¹ : ℝ)}

end Shannon
