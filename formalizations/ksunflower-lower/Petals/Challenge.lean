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

/-- No k distinct members have a common pairwise intersection. -/
def KSunflowerFree {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x : Fin k → Finset (Fin n), (∀ i, x i ∈ F) → Function.Injective x →
    ¬ ∃ C, ∀ i j, i ≠ j → x i ∩ x j = C

/-- Maximum size on an n-element ground set, without an antichain condition. -/
def sfNumber (k n : ℕ) : ℕ :=
  sSup {r | ∃ F : Finset (Finset (Fin n)), KSunflowerFree k F ∧ r = F.card}

/-- A ternary relation on letters. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- A weak triple in all coordinates forces equality of the three indices. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j l, (∀ c, H (w i c) (w j c) (w l c)) → i = j ∧ j = l

/-- The roots of sizes of finite codes of positive length. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Capacity in the ternary convention. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- The binary relation that forbids exactly two ones. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

open Filter Topology

/-- The three-petal case agrees with the binary triple capacity. -/
theorem sf_three : thetaSF 3 = capacity S2 := sorry

/-- The growth rate of families forbidding k distinct sets with equal pairwise intersections. -/
theorem sf_growth {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (sfNumber k n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (thetaSF k)) := sorry

/-- Fractional exclusion implies ordinary exclusion at unit prices. -/
theorem sf_fractional_le (k : ℕ) : fracSF k 1 1 ≤ thetaSF k := sorry

/-- The weighted fractional upper bound holds already at every finite length. -/
theorem sf_fractional_weight {k n : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {A : Finset (Word n)} (h : FractionalCode k A) :
    binaryWeight u v A ≤ max u (u + v - u/k) ^ n := sorry

/-- Weighted fractional capacity, including zero prices. -/
theorem sf_fractional_upper {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    fracSF k u v ≤ max u (u + v - u/k) := sorry

/-- The prefix-weight bound valid for every positive k. -/
theorem sf_geometric {k : ℕ} (hk : 1 ≤ k) : 2 - 2/(k:ℝ) ≤ fracSF k 1 1 := sorry

/-- The block estimate holds even under fractional exclusion. -/
theorem sf_fractional_lower {k : ℕ} (hk : 1 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ fracSF k 1 1 := sorry

/-- An absolute error constant for ordinary binary k-sunflowers. -/
theorem sf_lower {k : ℕ} (hk : 1 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ thetaSF k := sorry

/-- The leading coefficient for fractional codes is exactly one. -/
theorem sf_fractional_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * (2 - fracSF k 1 1)) atTop (𝓝 1) := sorry

/-- The ordinary capacity has deficit coefficient at most one. -/
theorem sf_limsup :
    limsup (fun k : ℕ => (k:ℝ) * (2 - thetaSF k)) atTop ≤ 1 := sorry

/-- The signed ten-site construction with four-position marks. -/
theorem sf4_marked : 1.65372 < thetaSF 4 := sorry

/-- The four-petal target. -/
theorem sf4_lower : 1.653683187194 < thetaSF 4 := sorry

/-- The two-phase 45-site construction. -/
theorem sf5_periodic : 1.72643 < thetaSF 5 := sorry

/-- The five-petal target. -/
theorem sf5_lower : 1.726421969008 < thetaSF 5 := sorry

end Shannon
