module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# Five-term progressions over the field of seven elements

How large can a subset of 𝔽₇ⁿ be if it contains no nonconstant five-term
arithmetic progression? Its maximal size has exponential growth rate
Θ(P₇,₅). We give strict lower bounds on this rate and also study the
cube where each coordinate must be nonzero.

All coordinates read the same five words in the same order. The ground
relation includes the constant progressions. All decimals are exact.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- A relation with five ordered roles on the alphabet α. -/
abbrev FiveRel (α : Type) := (Fin 5 → α) → Prop

variable {α ι : Type} {n : ℕ}

/-- If five indexed words satisfy the relation in every coordinate,
their indices must agree. Repetitions are allowed in the test. -/
def IsCode (H : FiveRel α) (w : ι → Fin n → α) : Prop :=
  ∀ t : Fin 5 → ι, (∀ j, H (fun i => w (t i) j)) → ∀ i, t i = t 0

/-- All positive lengths and all finite codes contribute rates. -/
def rates (H : FiveRel α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- The supremum of finite code rates. -/
def capacity (H : FiveRel α) : ℝ := sSup (rates H)

/-- Five consecutive terms of an arithmetic progression in 𝔽₇. -/
def P75 : FiveRel (ZMod 7) :=
  fun f => ∃ d : ZMod 7, ∀ i, f i = f 0 + (i.val : ZMod 7) * d

/-- The induced relation on the six nonzero elements. -/
def P75nz : FiveRel {a : ZMod 7 // a ≠ 0} :=
  fun f => P75 (fun i => (f i).val)

/-- Every five-term progression in the set has zero common difference. -/
def FiveAPFree (s : Set (Fin n → ZMod 7)) : Prop :=
  ∀ a d : Fin n → ZMod 7, (∀ i : Fin 5, a + (i.val : ZMod 7) • d ∈ s) → d = 0

/-- The largest size in the cube with allowed letters A. -/
def r75 (A : Set (ZMod 7)) (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 7), FiveAPFree s ∧
    (∀ x ∈ s, ∀ i, x i ∈ A) ∧ k = s.ncard}

open Filter Topology

/-- The symmetric construction with 131 blocks. -/
theorem f7_5ap_improved : 5.767241112198 < capacity P75 := sorry

/-- The strict lower bound on Θ(P₇,₅), with an exact decimal. -/
theorem f7_5ap_record : 5.767117060902 < capacity P75 := sorry

/-- The capacity is the ordinary exponential growth rate in the full cube. -/
theorem f7_5ap_growth :
    Tendsto (fun n : ℕ => (r75 Set.univ n : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity P75)) := sorry

/-- Large progression-free sets exist in every sufficiently large dimension. -/
theorem large_f7_5ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 7), FiveAPFree s ∧
      (5.767117060902 : ℝ) ^ n < s.ncard := sorry

/-- The single quartic block with three extra coordinates. -/
theorem f7_5ap_quartic :
    (7^9 - 21 * 7^5) * capacity P75 ^ 3 + 310 * 21 * 7^5 ≤ capacity P75 ^ 13 := sorry

/-- The strict numerical consequence of the single block. -/
theorem f7_5ap_quartic_bound : 5.76530 < capacity P75 := sorry

/-- The cube-root bound with all letters required to be nonzero. -/
theorem f7_5ap_nonzero :
    (169 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ capacity P75nz := sorry

/-- The growth rate of the largest sets in the punctured cube. -/
theorem f7_5ap_nonzero_growth :
    Tendsto (fun n : ℕ => (r75 {a | a ≠ 0} n : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity P75nz)) := sorry

end Shannon
