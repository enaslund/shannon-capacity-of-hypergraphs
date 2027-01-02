module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Seva Lev's binary-difference problem

How many points of 𝔽₃ⁿ can be chosen with no progression x, x+d, x+2d
whose step is nonzero and has every coordinate in {0,1}? The same
three words occupy the same roles throughout all coordinates.

The decimals are exact rationals. The unconditional bound uses a
six-dimensional cap. The last comparisons state their capset inputs
as explicit hypotheses.
-/

@[expose] public section
noncomputable section
namespace Shannon
namespace Lev

/-- A ternary relation on the letters of a word. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- Repeated indices are allowed in the test. For a relation containing
the diagonal, the test implies that the indexing is injective. -/
def IsCode {T : Type} (H : Weak α) (w : ι → T → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- Rates of finite codes in arbitrary positive dimension. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

/-- The supremum of these rates is the Shannon capacity. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- A zero sum in the field of order three. -/
def C3 : Weak (Fin 3) := fun a b c => a + b + c = 0

/-- The binary sunflower relation excludes exactly two ones. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- A constant or a positively oriented progression. The roles of the
three letters stay fixed when taking powers of this relation. -/
def L3 : Weak (Fin 3) := fun a b c => b - a = c - b ∧ (b - a = 0 ∨ b - a = 1)

/-- A subset of the vector space with no nonconstant progression of binary step. -/
def LevFree {n : ℕ} (s : Set (Fin n → ZMod 3)) : Prop :=
  ∀ x d : Fin n → ZMod 3, (∀ i, d i = 0 ∨ d i = 1) →
    x ∈ s → x + d ∈ s → x + d + d ∈ s → d = 0

/-- Largest size of a set with no nonconstant binary-step progression. -/
def levNumber (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 3), LevFree s ∧ k = s.ncard}

/-- Largest size of a cap in dimension n. -/
def capNumber (n : ℕ) : ℕ :=
  addRothNumber (Finset.univ : Finset (Fin n → ZMod 3))

/-- A weighted code has the sum of the product weights of its words.
We use this definition for nonnegative letter weights. -/
def weightedRates {α : Type} (H : Weak α) (u : α → ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (∑ i, ∏ j, u (w i j)) ^ (n⁻¹ : ℝ)}

/-- The supremum of the nth roots of weighted code sizes. -/
def weightedCapacity {α : Type} (H : Weak α) (u : α → ℝ) : ℝ :=
  sSup (weightedRates H u)

/-- Weighted binary sunflower capacity. The doubled letter has weight x. -/
def sunflower (x y : ℝ) : ℝ := weightedCapacity S2 ![x,y]

end Lev

open Lev Filter Topology

/-! ## Capacity and finite transfers -/

/-- The eight-coordinate transfer at the actual capset capacity. -/
theorem seva_lev_transfer : 189 * capacity C3 ^ 3 ≤ capacity L3 ^ 8 := sorry

/-- The eight-coordinate transfer for all block counts, including zero. -/
theorem seva_lev_finite (n : ℕ) :
    189 ^ n * capNumber (2*n) * capNumber n ≤ levNumber (8*n) := sorry

/-- Choose any two capsets, including empty sets. The set of encoded
words has exactly the size given by the block formula. -/
theorem seva_lev_blocks {n : ℕ} {U : Set (Fin (2*n) → ZMod 3)} {W : Set (Fin n → ZMod 3)}
    (hu : ThreeAPFree U) (hw : ThreeAPFree W) :
    ∃ s : Set (Fin (8*n) → ZMod 3), LevFree s ∧ s.ncard = 189^n * U.ncard * W.ncard := sorry

/-- The capacity consequence of the pair-sum construction. -/
theorem seva_lev_pair_transfer : 3 * capacity C3 ≤ capacity L3 ^ 2 := sorry

/-- The elementary transfer by pair sums. -/
theorem seva_lev_pair_finite (n : ℕ) : 3 ^ n * capNumber n ≤ levNumber (2*n) := sorry

/-- A code indexes a set that avoids progressions of nonzero binary difference. -/
theorem isCode_iff_levFree {ι : Type} {n : ℕ} (w : ι → Fin n → ZMod 3) :
    IsCode L3 w ↔ Function.Injective w ∧ LevFree (Set.range w) := sorry

/-- The nth roots of the extremal set sizes converge to the capacity. -/
theorem seva_lev_growth :
    Tendsto (fun n : ℕ => (levNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity L3)) := sorry

/-! ## Weighted binary substitution -/

/-- The two alternatives in the weighted transfer, valid at every positive weight. -/
theorem seva_lev_sunflower {z : ℝ} (hz : 0 < z) :
    min ((27 * capacity C3 ^ 3 * (6 * sunflower 1 z + 1)) ^ (8⁻¹ : ℝ))
        ((9 * capacity C3 ^ 2 * (1 + 2 * sunflower 1 z / z)) ^ (6⁻¹ : ℝ)) ≤
      capacity L3 := sorry

/-- Ten pairwise intersecting triples on six points with no sunflower. -/
theorem seva_lev_ten_words : ∃ w : Fin 10 → Fin 6 → Fin 2, IsCode S2 w ∧
    (∀ i, (∑ j, (w i j).val) = 3) ∧ ∀ i j, ∃ a, w i a = 1 ∧ w j a = 1 := sorry

/-- Substitution of the ten masks into six positions. -/
theorem seva_lev_ten_masks {z : ℝ} (hz : 0 < z) :
    sunflower 1 (10*z^3) ≤ sunflower 1 z ^ 6 := sorry

/-- The 998 expanded words are independent and have the stated weight enumerator. -/
theorem seva_lev_design_words : ∃ w : Fin 998 → Fin 18 → Fin 2, IsCode S2 w ∧ ∀ z : ℝ,
    (∑ i, ∏ j, ![1,z] (w i j)) = 786*z^14 + 212*z^12 := sorry

/-- The eighteen coordinates obtained by splitting six of the twelve positions. -/
theorem seva_lev_expanded_design {z : ℝ} (hz : 0 < z) :
    786*z^14 + 212*z^12 ≤ sunflower 1 z ^ 18 := sorry

/-- Four iterations of the ten masks. -/
theorem seva_lev_four_rounds {z : ℝ} (hz : 0 < z) :
    10^40*z^81 ≤ sunflower 1 z ^ 1296 := sorry

/-- Three iterations followed by the expanded design. -/
theorem seva_lev_combined {z : ℝ} (hz : 0 < z) :
    786*(10^13*z^27)^14 + 212*(10^13*z^27)^12 ≤ sunflower 1 z ^ 3888 := sorry

/-- A sufficient condition for a strict lower bound using only rational operations
on a capset bound and two positive parameters. -/
theorem seva_lev_design_transfer {c k z t : ℝ}
    (hc : 0 < c) (hC : c ≤ capacity C3) (hk : 0 < k) (hz : 0 < z)
    (a : t^8 < 27*c^3*(6*k+1)) (b : t^6 < 9*c^2*(1+2*k/z))
    (h : k^3888 ≤ 786*(10^13*z^27)^14 + 212*(10^13*z^27)^12) :
    t < capacity L3 := sorry

/-! ## Unconditional bounds -/

/-- The six-dimensional cap used in the unconditional estimate. -/
theorem seva_lev_hill : 112 ≤ capNumber 6 := sorry

/-- The expanded design with the six-dimensional cap. -/
theorem seva_lev_unconditional : 2.58729124 < capacity L3 := sorry

/-- In every sufficiently large dimension one can take more than 2.58729124ⁿ points. -/
theorem large_seva_lev_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), LevFree s ∧
      (2.58729124 : ℝ) ^ n < s.ncard := sorry

/-! ## Numerical bounds with explicit capset inputs -/

/-- The eight-coordinate comparison with a rounded capset input. -/
theorem seva_lev_basic_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60791299 < capacity L3 := sorry

/-- The ten-mask comparison at the same input. -/
theorem seva_lev_ten_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60879463 < capacity L3 := sorry

/-- The expanded design with the shorter capset input. -/
theorem seva_lev_design_short (h : 2.24540232 ≤ capacity C3) :
    2.60900157 < capacity L3 := sorry

/-- The expanded-design comparison at the same input. -/
theorem seva_lev_design_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60900193 < capacity L3 := sorry

/-- The stronger capset input gives sets of this size in all sufficiently large dimensions. -/
theorem large_seva_lev_free_of_cap (h : 2.2454031561 ≤ capacity C3) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), LevFree s ∧
      (2.60900193 : ℝ) ^ n < s.ncard := sorry

end Shannon
