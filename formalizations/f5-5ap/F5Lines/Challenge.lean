module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# Line-free sets over the five-element field

The five rows are ordered consistently across all positions. An affine
line has a reading of the form x + t d as t runs from 0 to 4. Constant
readings are allowed. All decimal lower bounds are exact rationals.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- A relation on five ordered letters. -/
abbrev FiveRel (α : Type) := (Fin 5 → α) → Prop

variable {α ι : Type} {n : ℕ}

/-- Every five words passing the test in each coordinate have equal indices. -/
def IsCode (H : FiveRel α) (w : ι → Fin n → α) : Prop :=
  ∀ i : Fin 5 → ι, (∀ c, H fun t => w (i t) c) → ∀ t u, i t = i u

/-- The nth roots of the sizes of all finite codes of positive length. -/
def rates (H : FiveRel α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity of a five-row relation. -/
def capacity (H : FiveRel α) : ℝ := sSup (rates H)

/-- Affine lines over the five-element field, including constant readings. -/
def P55 : FiveRel (ZMod 5) :=
  fun y => ∃ x d : ZMod 5, ∀ t, y t = x + t.val * d

/-- Zero-sum readings over the same field. -/
def Z : FiveRel (ZMod 5) := fun y => ∑ t, y t = 0

/-- A subset of the vector space containing no full affine line. -/
def LineFree (s : Set (Fin n → ZMod 5)) : Prop :=
  ∀ x d : Fin n → ZMod 5, (∀ t : ZMod 5, x + t • d ∈ s) → d = 0

/-- Maximum cardinality of a line-free set in dimension n. -/
def lineFreeNumber (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 5), LineFree s ∧ s.ncard = k}

/-- A strict lower bound for the five-row zero-sum relation. -/
theorem f5_zero_sum_record :
    2.208299673146382193638823438372424544225565078 < capacity Z := sorry

/-- A six-coordinate lift from zero-sum codes to line-free codes. -/
theorem f5_5ap_lift :
    5^5 * capacity Z ≤ capacity P55 ^ 6 := sorry

/-- The strict lower bound for Θ(P₅,₅). -/
theorem f5_5ap_record :
    4.363329446614093268789174094845 < capacity P55 := sorry

/-- The nth root of the maximum line-free set size tends to Θ(P₅,₅). -/
theorem f5_5ap_growth :
    Tendsto (fun n => (lineFreeNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity P55)) := sorry

/-- Line-free sets beating the stated base in all sufficiently large dimensions. -/
theorem large_f5_5ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), LineFree s ∧
      (4.363329446614093268789174094845 : ℝ)^n < s.ncard := sorry

end Shannon
