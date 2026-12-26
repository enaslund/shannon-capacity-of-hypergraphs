module

public import Shannon.Capacity
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Turning a block construction into a weighted inequality

The hypotheses of the product argument are isolated in `ProductLaws`.
In particular the finite implication `signed_projection` and the corresponding
transport of ordinary codes make no assumption about valuations. We use a
sum type for each substitution, so choices of block labels are explicit.
-/

namespace Shannon
open scoped NNReal

/-- The zero letter is doubled. -/
def S2 : Weak (Fin 2) := fun a b c => a.val + b.val + c.val ≠ 2

/-- All weak tuples, including the diagonal, are stored. -/
structure Weighted where
  Letter : Type
  [finite : Fintype Letter]
  H : Weak Letter
  diag : ∀ i, H i i i
  mass : Letter → ℝ≥0

attribute [instance] Weighted.finite

namespace Weighted

def atom (a : ℝ≥0) : Weighted where
  Letter := Unit
  H _ _ _ := True
  diag _ := trivial
  mass _ := a

def sun (a b : ℝ≥0) : Weighted where
  Letter := Fin 2
  H := S2
  diag := by unfold S2; decide
  mass i := if i = 0 then a else b

def signed (a b c : ℝ≥0) : Weighted where
  Letter := Fin 3
  H := Ak 2
  diag := Ak_diag 2
  mass i := if i = 0 then a else if i = 1 then b else c

def prod (X Y : Weighted) : Weighted where
  Letter := X.Letter × Y.Letter
  H a b c := X.H a.1 b.1 c.1 ∧ Y.H a.2 b.2 c.2
  diag _ := ⟨X.diag _,Y.diag _⟩
  mass i := X.mass i.1 * Y.mass i.2

/-- Independent union for `false`, ordered sunflower substitution for `true`. -/
def pair (s : Bool) (X Y : Weighted) : Weighted where
  Letter := X.Letter ⊕ Y.Letter
  H
    | .inl a, .inl b, .inl c => X.H a b c
    | .inr a, .inr b, .inr c => Y.H a b c
    | .inl _, .inl _, .inr _ | .inl _, .inr _, .inl _ | .inr _, .inl _, .inl _ => s = true
    | _, _, _ => False
  diag
    | .inl a => X.diag a
    | .inr a => Y.diag a
  mass := Sum.elim X.mass Y.mass

/-- Substitution in the three roles of A₂. -/
def triple (X Y Z : Weighted) : Weighted where
  Letter := X.Letter ⊕ Y.Letter ⊕ Z.Letter
  H
    | .inl a, .inl b, .inl c => X.H a b c
    | .inr (.inl a), .inr (.inl b), .inr (.inl c) => Y.H a b c
    | .inr (.inr a), .inr (.inr b), .inr (.inr c) => Z.H a b c
    | .inr _, .inr _, .inr _ => True
    | .inl _, .inr (.inl _), .inr (.inl _) | .inl _, .inr (.inr _), .inr (.inr _) => True
    | .inr (.inl _), .inl _, .inr (.inl _) | .inr (.inr _), .inl _, .inr (.inr _) => True
    | .inr (.inl _), .inr (.inl _), .inl _ | .inr (.inr _), .inr (.inr _), .inl _ => True
    | _, _, _ => False
  diag
    | .inl a => X.diag a
    | .inr (.inl a) => Y.diag a
    | .inr (.inr a) => Z.diag a
  mass := Sum.elim X.mass (Sum.elim Y.mass Z.mass)

structure Reading (X Y : Weighted) where
  word : X.Letter → Y.Letter
  projects : ∀ x y z, Y.H (word x) (word y) (word z) → X.H x y z
  weights : ∀ x, Y.mass (word x) = X.mass x

theorem Reading.isCode {X Y : Weighted} (f : Reading X Y)
    {n : ℕ} {ι : Type} {w : ι → Fin n → X.Letter} (hw : IsCode X.H w) :
    IsCode Y.H (fun i j => f.word (w i j)) :=
  fun i j k h => hw i j k fun c => f.projects _ _ _ (h c)

/-- Physical weights of each codeword, including all repetitions, are unchanged. -/
theorem Reading.weight {X Y : Weighted} (f : Reading X Y)
    {n : ℕ} (w : Fin n → X.Letter) :
    ∏ j, Y.mass (f.word (w j)) = ∏ j, X.mass (w j) := by
  simp only [f.weights]

/-- These are the fragment of the valuation theorem required by the product
rule. The inequalities for substitutions allow lower estimates on the blocks.
`read` follows from quotient recursion using a singleton for each letter. -/
structure ProductLaws (V : Weighted → ℝ≥0) : Prop where
  atom_eq : ∀ a, V (atom a) = a
  prod_eq : ∀ X Y, V (prod X Y) = V X * V Y
  read : ∀ {X Y}, Reading X Y → V X ≤ V Y
  union_le : ∀ X Y, V X + V Y ≤ V (pair false X Y)
  sun_le : ∀ {a b X Y}, a ≤ V X → b ≤ V Y → V (sun a b) ≤ V (pair true X Y)
  signed_le : ∀ {a b c X Y Z}, a ≤ V X → b ≤ V Y → c ≤ V Z →
    V (signed a b c) ≤ V (triple X Y Z)

def step (v a b c : ℝ≥0) : Weighted :=
  triple (atom a) (pair true (atom (v*c)) (pair false (atom (v*a)) (atom b)))
    (pair true (atom (v*b)) (atom c))

abbrev Six := Unit ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)

/-- In order these are the cells 3, 2, 0, 4, 1, 5 of the product. -/
def cell : Six → Fin 2 × Fin 3
  | .inl _ => (1,0)
  | .inr (.inl (.inl _)) => (0,2)
  | .inr (.inl (.inr (.inl _))) => (0,0)
  | .inr (.inl (.inr (.inr _))) => (1,1)
  | .inr (.inr (.inl _)) => (0,1)
  | .inr (.inr (.inr _)) => (1,2)

private theorem six_cases (P : Six → Prop)
    (h0 : P (.inl ()))
    (h1 : P (.inr (.inl (.inl ()))))
    (h2 : P (.inr (.inl (.inr (.inl ())))))
    (h3 : P (.inr (.inl (.inr (.inr ())))))
    (h4 : P (.inr (.inr (.inl ()))))
    (h5 : P (.inr (.inr (.inr ())))) : ∀ x, P x := by
  rintro (_ | ((_ | (_ | _)) | (_ | _))) <;> assumption

set_option maxHeartbeats 1000000 in
theorem signed_projection (v a b c : ℝ≥0) :
    ∀ x y z : Six, (prod (sun v 1) (signed a b c)).H (cell x) (cell y) (cell z) →
      (step v a b c).H x y z := by
  apply six_cases <;> apply six_cases <;> apply six_cases <;>
    simp [step, triple, pair, atom, prod, sun, signed, cell, S2, Ak]

def stepReading (v a b c : ℝ≥0) :
    Reading (step v a b c) (prod (sun v 1) (signed a b c)) where
  word := cell
  projects := signed_projection v a b c
  weights := by
    change ∀ x : Six, _
    apply six_cases <;> simp [step, triple, pair, atom, prod, sun, signed, cell]

/-- The shared one-coordinate recursion of Part II, for every valuation
satisfying the stated product and quotient laws. -/
theorem signed_recursion {V : Weighted → ℝ≥0} (L : ProductLaws V) (v a b c : ℝ≥0) :
    V (signed a (V (sun (v*c) (v*a+b))) (V (sun (v*b) c))) ≤
      V (sun v 1) * V (signed a b c) := by
  rw [← L.prod_eq]
  refine le_trans ?_ (L.read (stepReading v a b c))
  apply L.signed_le (L.atom_eq _).ge
  · apply L.sun_le (L.atom_eq _).ge
    simpa only [L.atom_eq] using L.union_le (atom (v*a)) (atom b)
  · exact L.sun_le (L.atom_eq _).ge (L.atom_eq _).ge

end Weighted
end Shannon
