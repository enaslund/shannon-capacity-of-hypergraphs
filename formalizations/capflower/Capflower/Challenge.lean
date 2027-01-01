module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
/-!
# Hypergraph Shannon capacity

A code consists of words of a fixed positive length. If three words read
a weak triple at every position, their indices must all be equal. The
test includes triples with repeated indices. We write Θ for the supremum
of the n-th roots of code sizes over lengths n ≥ 1.

The transfer theorem accepts any positive capset lower bound. All
decimals are exact rationals.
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

/-- A zero in a weak signed triple forces equality of the other two symbols. -/
def Ak (k : ℕ) : Weak (Fin (k+1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- Read sums modulo three. The proper weak triples up to permutation
are 001, 112, 220 and 012. -/
def CF : Weak (Fin 3) := fun a b c => (a + b + c).val ≠ 2

/-- The proper weak triples are 001, 112 and 220 up to permutation. -/
def Cyclic3 : Weak (Fin 3) := fun a b c => (a = b ∧ b = c) ∨ (a + b + c).val = 1

/-- A weighted code has the sum of the product weights of its words.
We use this definition for nonnegative letter weights. -/
def weightedRates {α : Type} (H : Weak α) (u : α → ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (∑ i, ∏ j, u (w i j)) ^ (n⁻¹ : ℝ)}

/-- The supremum of the nth roots of weighted code sizes. -/
def weightedCapacity {α : Type} (H : Weak α) (u : α → ℝ) : ℝ :=
  sSup (weightedRates H u)

/-- A capset coordinate and a sunflower coordinate with weights x and y. -/
def capsetSunflower (x y : ℝ) : ℝ :=
  weightedCapacity (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2)
    (fun a => if a.2 = 0 then x else y)

/-- Any positive lower bound for Θ(C₃) can be substituted directly. -/
theorem capflower_of_capset {g : ℝ} (hg : 0 < g) (le : g ≤ Θ C3) :
    max (4613 * g / (2866 * g + 1)) (Real.sqrt (Real.sqrt (85 * g / 29))) < Θ CF := sorry

/-- The strict rational comparison at the true capset capacity. -/
theorem capflower_rational :
    4613 * Θ C3 / (2866 * Θ C3 + 1) < Θ CF := sorry

/-- The binary capset bound suffices for the first decimal corollary. -/
theorem capflower_lower (h : 2 ≤ Θ C3) : 1.60923007 < Θ CF := sorry

/-- The stronger decimal at the capset input 2.24538. -/
theorem capflower_lower_refined (h : 2.24538 ≤ Θ C3) : 1.60931028 < Θ CF := sorry

/-- Combining the first rational bound with the parabolic lift removes
the need for any numerical capset estimate. -/
theorem capflower_unconditional : 1.60930480 < Θ CF := sorry

/-- A second transfer from the capset capacity, by the triangle in the binary cube. -/
theorem capflower_power : 85 * Θ C3 < 29 * Θ CF ^ 4 := sorry

/-- The power comparison alone suffices at a capset input of 2.3. -/
theorem capflower_power_decimal (h : 2.3 ≤ Θ C3) : 1.61134 < Θ CF := sorry

/-- The nine-word cube with only unweighted capacities on the right. -/
theorem capflower_cubic :
    Θ C3 + 2 * Θ CF * (Θ S2 - 1) ≤ Θ CF ^ 3 := sorry

/-- The parabolic lift from capflower codes to capsets. -/
theorem capflower_parabola : 3 * Θ CF ≤ Θ C3 ^ 2 := sorry

/-- The binary restriction of CF is the sunflower relation. -/
theorem sunflower_le_capflower : Θ S2 ≤ Θ CF := sorry

/-- Four independent words over each of the three labels. -/
theorem capflower_four : 4 ≤ Θ CF ^ 3 := sorry

/-- The reflected line in two capflower coordinates. -/
theorem capset_le_capflower_sq : Θ C3 ≤ Θ CF ^ 2 := sorry

/-- Two capset coordinates in the larger block of the twelve-word construction. -/
theorem capflower_quartic :
    Θ C3 + Θ C3 ^ 2 * (Θ S2 - 1) ≤ Θ CF ^ 4 := sorry

/-- A uniform improvement on the weight of the all-zero codeword. -/
theorem sunflower_weighted_gap {t : ℝ} (ht : 0 < t) (h : t ≤ 3) :
    (729/728 : ℝ)^2 * t < weightedCapacity S2 ![t,1] := sorry

/-- The quartic and the ten triples improve the reflected-line estimate by a fixed factor. -/
theorem capflower_square :
    729 * Θ C3 < 728 * Θ CF ^ 2 := sorry

/-- The signed relation A₂ contributes through the square of the nine-word cube. -/
theorem capflower_sixth :
    Θ C3 ^ 2 + 2 * Θ CF * (Θ C3 + Θ CF) * (Θ (Ak 2) - 1) ≤ Θ CF ^ 6 := sorry

/-- One capset letter and one binary letter represent each label twice. -/
theorem capflower_product :
    2 * Θ CF ≤ Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) := sorry

/-- The direct product dominates the product of the two capacities. -/
theorem capset_sunflower_product :
    Θ C3 * Θ S2 ≤ Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) := sorry

/-- The cubic retains the capacity of the product even if the two
individual capacities are attained by different valuations. -/
theorem capflower_joint_cubic :
    Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) +
      2 * Θ CF * Θ S2 * (Θ S2 - 1) ≤ Θ S2 * Θ CF ^ 3 := sorry

/-- The product with the cyclic triangle lies between the two sides of the
parabolic comparison. Equality at the ends forces equality throughout. -/
theorem capflower_cycle_product :
    3 * Θ CF ≤ Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ∧
    Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤ Θ C3 ^ 2 := sorry

/-- A repeated word and a second word give a matrix of rank at most two per site. -/
theorem cyclic3_le_two : Θ Cyclic3 ≤ 2 := sorry

/-- Below the given threshold the cyclic triangle and the capset graph
have strictly supermultiplicative capacity. -/
theorem capflower_activation (h : 464 * Θ C3 ^ 3 ≤ 6885) :
    Θ C3 * Θ Cyclic3 < 3 * Θ CF ∧
    Θ C3 * Θ Cyclic3 <
      Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) := sorry

/-- The stronger form of the cubic uses the full weighted binary capacity. -/
theorem capflower_weighted_cubic :
    weightedCapacity S2 ![2 * Θ CF, Θ C3] ≤ Θ CF ^ 3 := sorry

/-- The twelve words give the binary capacity at weights Γ and 1. -/
theorem capflower_weighted_quartic :
    Θ C3 * weightedCapacity S2 ![Θ C3, 1] ≤ Θ CF ^ 4 := sorry

/-- The signed comparison before averaging the two arms. -/
theorem capflower_weighted_sixth :
    weightedCapacity (Ak 2) ![Θ C3 ^ 2, 4 * Θ CF * Θ C3, 4 * Θ CF ^ 2] ≤ Θ CF ^ 6 := sorry

/-- The weighted product dominates the product of the separate capacities. -/
theorem capset_sunflower_weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Θ C3 * weightedCapacity S2 ![x,y] ≤ capsetSunflower x y := sorry

/-- The cyclic product gives a common lower bound for every binary weighting. -/
theorem capflower_weighted_cycle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤
      3 * capsetSunflower x y := sorry

/-- For arbitrary binary weights the product supplies the upper bound. -/
theorem capflower_weighted_shear {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * Θ CF ≤ capsetSunflower x y := sorry

/-- At weights 2 and 1 the product is bounded by the capset square. -/
theorem capflower_weighted_parabola :
    Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤
      capsetSunflower 2 1 ∧ capsetSunflower 2 1 ≤ Θ C3 ^ 2 := sorry

/-- The quartic controls the joint product even if its capacity
exceeds the product of the two capacities. -/
theorem capflower_weighted_joint :
    capsetSunflower (Θ C3) 1 ≤ Θ CF ^ 4 := sorry

/-- Equivalently, Θ(CF) ≤ 3 / 2^(2/3). -/
theorem capflower_upper : 4 * Θ CF ^ 3 ≤ 27 := sorry

/-- Every binary word gives a capset point, while the capflower rate is below two. -/
theorem capflower_lt_capset : Θ CF < Θ C3 := sorry

/-- The polynomial bound also makes the deletion bound strict. -/
theorem capflower_lt_sunflower_add_one : Θ CF < Θ S2 + 1 := sorry

/-- Above Γ = 3 / 2^(1/3) the polynomial bound forces a strict parabolic comparison. -/
theorem capflower_parabola_of_large_capset (h : 729 < 4 * Θ C3 ^ 6) :
    3 * Θ CF < Θ C3 ^ 2 := sorry

/-- A common factor below one works for the parabolic lift of every
finite capflower code, independently of its length. -/
theorem capflower_finite :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι]
      {w : ι → Fin n → Fin 3}, IsCode CF w →
        3^n * (Fintype.card ι : ℝ) ≤ r * (Θ C3 ^ 2)^n := sorry

/-- In particular each finite code rate satisfies a strict inequality. -/
theorem capflower_rate {x : ℝ} (hx : x ∈ rates CF) : 3 * x < Θ C3 ^ 2 := sorry

end Shannon
