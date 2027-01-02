module

public import F7AP.Rules
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The period of 238 scalar coordinates

We can prescribe the final state by giving an empty suffix set to the
other state. In particular, the bound on each entry has no prefactor.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- j short rules followed by one long rule, in reading order. -/
def f7Block (j : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u : ℝ := x^2 / 26
  (26 : ℝ)^(36 + j) • !![36 * u + j, (324 * u + 47 * (j : ℝ)) / 26; 26, 47]

/-- The spacings 2, 3 and 3 use eight short rules and three long rules. -/
def f7Period (x : ℝ) := f7Block 2 x * f7Block 3 x ^ 2

/-- The larger characteristic root of a positive two-by-two matrix. -/
def radius2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1)^2 + 4 * M 0 1 * M 1 0)) / 2

namespace Seven
local notation "θ" => capacity4 P74
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Left multiplication takes every compatible suffix pair to another
and increases the number of physical coordinates by d. -/
def Acts (M : Mat) (d : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃x y : ℝ⦄, Pair n x y →
    Pair (d + n) (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y)

namespace Acts

variable {M N : Mat} {d e : ℕ}

lemma mul (h : Acts M d) (k : Acts N e) : Acts (M * N) (d + e) := by
  intro n x y p
  convert h (k p) using 1
  · exact add_assoc _ _ _
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring

lemma pow (h : Acts M d) (n : ℕ) : Acts (M^n) (d * n) := by
  induction n with
  | zero =>
    intro m x y p
    simpa using p
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h

/-- The closed formula for a spacing j is TʲD(x) at every real x.
The long matrix D(x) is the block with spacing zero. -/
lemma block_formula (j : ℕ) (x : ℝ) :
    f7Block j x = (!![26, 1; 0, 26] : Mat)^j * f7Block 0 x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← ih]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, f7Block, pow_succ] <;> ring

lemma block (j : ℕ) : Acts (f7Block j θ) (74 + 2 * j) := by
  have short : Acts !![26, 1; 0, 26] 2 := by
    intro n x y p
    simpa using p.short
  have long : Acts (f7Block 0 θ) 74 := by
    intro n x y p
    convert p.long using 1 <;> norm_num [f7Block] <;> ring
  rw [block_formula, Nat.add_comm]
  exact (short.pow j).mul long

lemma period : Acts (f7Period θ) 238 :=
  (block 2).mul ((block 3).pow 2)

lemma entries (h : Acts M d) (i j : Fin 2) : 0 ≤ M i j ∧ M i j ≤ θ^d := by
  have a : Pair 0 1 0 := ⟨Unit, inferInstance, {()}, ∅, rfl, Price.single _, Price.zero _,
    fun _ _ _ _ _ _ _ => ⟨id, id⟩⟩
  have b : Pair 0 0 1 := ⟨Unit, inferInstance, ∅, {()}, rfl, Price.zero _, Price.single _,
    fun _ _ _ _ ha => ha.elim⟩
  have u : Pair d (M 0 0) (M 1 0) := by simpa using h a
  have v : Pair d (M 0 1) (M 1 1) := by simpa using h b
  fin_cases i <;> fin_cases j
  · exact u.bounds.1
  · exact v.bounds.1
  · exact u.bounds.2
  · exact v.bounds.2

end Acts

lemma powers (h : ℕ) (i j : Fin 2) : 0 ≤ (f7Period θ ^ h) i j ∧
    (f7Period θ ^ h) i j ≤ θ^(238 * h) :=
  (Acts.period.pow h).entries i j

end Seven
end Shannon
