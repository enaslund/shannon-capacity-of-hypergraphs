module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Four-term progression-free sets over the field of seven elements

How large can a subset of 𝔽₇ⁿ be if it contains no four-term arithmetic
progression with nonzero difference? We bound the exponential growth
rate below by the unique positive solution of a two-by-two matrix
equation. In particular the rate exceeds 5.158206247714531362619060397353.
The decimal denotes an exact rational.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- An ordered four-place relation, including the constant tuples in our application. -/
abbrev Weak4 (α : Type) := α → α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- The four roles stay fixed across the coordinates of a word. -/
def IsCode4 (H : Weak4 α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k l, (∀ t, H (w i t) (w j t) (w k t) (w l t)) → i = j ∧ j = k ∧ k = l

/-- Rates contributed by all finite codes of positive length. -/
def rates4 (H : Weak4 α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode4 H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity for an ordered four-place relation. -/
def capacity4 (H : Weak4 α) : ℝ := sSup (rates4 H)

/-- Consecutive differences agree in the field of seven elements. -/
def P74 : Weak4 (ZMod 7) := fun a b c d => a + c = b + b ∧ b + d = c + c

/-- A set contains no four-term progression with nonzero common difference. -/
def FourAPFree {G : Type} [AddCommGroup G] (s : Set G) : Prop :=
  ∀ x d, x ∈ s → x + d ∈ s → x + d + d ∈ s → x + d + d + d ∈ s → d = 0

/-- Maximum size of a four-term progression-free subset of 𝔽₇ⁿ. -/
def r74 (n : ℕ) :=
  sSup {k : ℕ | ∃ s : Set (Fin n → ZMod 7), FourAPFree s ∧ k = s.ncard}

/-- j short rules followed by one long rule, in reading order. -/
def f7Block (j : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u : ℝ := x^2 / 26
  (26 : ℝ)^(36 + j) • !![36 * u + j, (324 * u + 47 * (j : ℝ)) / 26; 26, 47]

/-- The spacings 2, 3 and 3 use eight short rules and three long rules. -/
def f7Period (x : ℝ) := f7Block 2 x * f7Block 3 x ^ 2

/-- The larger characteristic root of a positive two-by-two matrix. -/
def radius2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1)^2 + 4 * M 0 1 * M 1 0)) / 2

/-- The strict lower bound for the four-term progression relation on 𝔽₇. -/
theorem f7_4ap_record :
    5.158206247714531362619060397353 < capacity4 P74 := sorry

/-- The ordinary limit of the nth roots of the maximum set sizes equals capacity. -/
theorem f7_4ap_growth :
    Tendsto (fun n : ℕ => (r74 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity4 P74)) := sorry

/-- Every sufficiently large dimension admits a set larger than the stated power. -/
theorem large_f7_4ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 7), FourAPFree s ∧
      (5.158206247714531362619060397353 : ℝ)^n < s.ncard := sorry

/-- A 26-point alphabet in the plane gives this bound on its own. -/
theorem f7_4ap_plane : Real.sqrt 26 ≤ capacity4 P74 := sorry

/-- Fix both the initial and the final state of a path through h periods. -/
theorem f7_4ap_powers (h : ℕ) (i j : Fin 2) :
    (f7Period (capacity4 P74) ^ h) i j ≤ capacity4 P74 ^ (238 * h) := sorry

/-- At the true capacity the cost is above both diagonal entries,
and the determinant of zI minus the period matrix is nonnegative. -/
theorem f7_4ap_determinant :
    let x := capacity4 P74
    let M := f7Period x
    let z := x^238
    M 0 0 < z ∧ M 1 1 < z ∧ M 0 1 * M 1 0 ≤ (z - M 0 0) * (z - M 1 1) := sorry

/-- The explicit root formula equals the spectral radius over ℂ. -/
theorem f7_4ap_radius (x : ℝ) (hx : 0 < x) :
    spectralRadius ℂ ((f7Period x).map Complex.ofReal) =
      ENNReal.ofReal (radius2 (f7Period x)) := sorry

/-- The spectral radius at capacity is bounded by the cost of 238 coordinates. -/
theorem f7_4ap_matrix :
    spectralRadius ℂ ((f7Period (capacity4 P74)).map Complex.ofReal) ≤
      ENNReal.ofReal (capacity4 P74 ^ 238) := sorry

/-- At the target rational the determinant has the opposite sign. -/
theorem f7_4ap_test :
    let q : ℝ := 5.158206247714531362619060397353
    let M := f7Period q
    let z := q^238
    M 0 0 < z ∧ M 1 1 < z ∧ (z - M 0 0) * (z - M 1 1) < M 0 1 * M 1 0 := sorry

/-- The unique positive solution of the spectral equation lies strictly
above the rational target and is itself a lower bound on capacity. -/
theorem f7_4ap_exact :
    ∃ r : ℝ, 0 < r ∧ r^238 = radius2 (f7Period r) ∧
      (∀ x : ℝ, 0 < x → x^238 = radius2 (f7Period x) → x = r) ∧
      5.158206247714531362619060397353 < r ∧ r ≤ capacity4 P74 := sorry

end Shannon
