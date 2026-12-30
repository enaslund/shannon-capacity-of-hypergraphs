module

public import Shannon.Target
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Six and seven binary coordinates

A path records one child choice at each quotient, from the root down.
A list of masks with a common path denotes an independent sum. Masks
encode the positions of ones.
-/

namespace Shannon.Seeds

def bit (x i : ℕ) : Fin 2 := if x.testBit i then 1 else 0

/-- The coordinatewise weak relation used in the two product powers. -/
def weak (n : ℕ) : Weak ℕ := fun x y z ↦
  ∀ i : Fin n, S2 (bit x i) (bit y i) (bit z i)

/-- An OR/XOR comparison tests that no position is one exactly twice. -/
theorem weak_mask {n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n) :
    weak n x y z ↔ (x ||| y ||| z) = (x ^^^ y ^^^ z) := by
  have h (i : ℕ) : S2 (bit x i) (bit y i) (bit z i) ↔
      (x ||| y ||| z).testBit i = (x ^^^ y ^^^ z).testBit i := by
    simp only [S2, bit, Nat.testBit_or, Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> cases z.testBit i <;> decide
  constructor
  · intro H
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact (h i).mp (H ⟨i,hi⟩)
    · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hi)
      simp only [Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_eq_false_of_lt (hx.trans_le hp), Nat.testBit_eq_false_of_lt (hy.trans_le hp),
        Nat.testBit_eq_false_of_lt (hz.trans_le hp)]
      rfl
  · exact fun e i ↦ (h i).mpr (congrArg (fun a : ℕ ↦ a.testBit i) e)

/-- H has the eight proper orbits listed in the six-coordinate table.
The integer code places the sorted digits in decimal order. -/
def H (a b c : Fin 4) : Prop :=
  let lo := min a.val (min b.val c.val)
  let hi := max a.val (max b.val c.val)
  let mid := a.val + b.val + c.val - lo - hi
  (a = b ∧ b = c) ∨ 100*lo + 10*mid + hi ∈ ([11,22,33,112,113,123,223,233] : List ℕ)

/-- Three groups with proper patterns 001, 002 and 012. -/
def segment (i j k : Fin 3) : Prop :=
  (i = j ∧ j = k) ∨
  ((i = 0 ∨ j = 0 ∨ k = 0) ∧ (i = 0 ∨ (i ≠ j ∧ i ≠ k)) ∧ (j = 0 ∨ j ≠ k))

inductive Choice
  | A (i : Fin 3)
  | S (i : Fin 2)
  | segment (i : Fin 3)
  | shell (i : Fin 4)
  | disjoint (i : Fin 2)
  deriving DecidableEq

open Choice

/-- This test is called only at the first separation. A disjoint sum
forbids separation, as do paths of different kinds. -/
def branch : Choice → Choice → Choice → Bool
  | .A i, .A j, .A k => by
    letI : Decidable (Ak 2 i j k) := by unfold Ak; infer_instance
    exact decide (Ak 2 i j k)
  | .S i, .S j, .S k => decide (i.val + j.val + k.val ≠ 2)
  | .segment i, .segment j, .segment k => by
    letI : Decidable (Seeds.segment i j k) := by unfold Seeds.segment; infer_instance
    exact decide (Seeds.segment i j k)
  | .shell i, .shell j, .shell k => by
    letI : Decidable (H i j k) := by unfold H; infer_instance
    exact decide (H i j k)
  | _, _, _ => false

abbrev Trail := List Choice
abbrev Entry := ℕ × Trail

def descend (x y z : ℕ) : Trail → Trail → Trail → Bool
  | [], [], [] => decide (x = y ∧ y = z)
  | a::u, b::v, c::w =>
    if a = b ∧ b = c then descend x y z u v w else branch a b c
  | _, _, _ => false

def compatible : Weak Entry := fun x y z ↦
  descend x.1 y.1 z.1 x.2 y.2 z.2 = true

def prepend (t : Choice) (x : Entry) : Entry := (x.1,t :: x.2)

/-- A repeated child always passes the check to the next level. -/
lemma same (t : Choice) (x y z : Entry) :
    compatible (prepend t x) (prepend t y) (prepend t z) ↔ compatible x y z := by
  simp [compatible,prepend,descend]

lemma signed {i j k : Fin 3} {x y z : Entry}
    (h : compatible (prepend (.A i) x) (prepend (.A j) y) (prepend (.A k) z)) :
    Ak 2 i j k := by
  by_cases he : i = j ∧ j = k
  · exact .inl he
  simpa [compatible,prepend,descend,he,branch] using h

lemma binary {i j k : Fin 2} {x y z : Entry}
    (h : compatible (prepend (.S i) x) (prepend (.S j) y) (prepend (.S k) z)) :
    S2 i j k := by
  by_cases he : i = j ∧ j = k
  · obtain ⟨rfl,rfl⟩ := he
    have hd : ∀ i, S2 i i i := by unfold S2; decide
    exact hd _
  simpa [compatible,prepend,descend,he,branch,S2] using h

lemma segment_roles {i j k : Fin 3} {x y z : Entry}
    (h : compatible (prepend (.segment i) x) (prepend (.segment j) y) (prepend (.segment k) z)) :
    Seeds.segment i j k := by
  by_cases he : i = j ∧ j = k
  · exact .inl he
  simpa [compatible,prepend,descend,he,branch] using h

lemma four_roles {i j k : Fin 4} {x y z : Entry}
    (h : compatible (prepend (.shell i) x) (prepend (.shell j) y) (prepend (.shell k) z)) :
    H i j k := by
  by_cases he : i = j ∧ j = k
  · exact .inl he
  simpa [compatible,prepend,descend,he,branch] using h

lemma separate {i j k : Fin 2} {x y z : Entry}
    (h : compatible (prepend (.disjoint i) x) (prepend (.disjoint j) y)
      (prepend (.disjoint k) z)) : i = j ∧ j = k := by
  by_contra he
  simp [compatible,prepend,descend,he,branch] at h

lemma independent {x y z : ℕ} :
    compatible (x,[]) (y,[]) (z,[]) ↔ x = y ∧ y = z := by
  simp [compatible,descend]

def row (path : Trail) (masks : List ℕ) : List Entry :=
  masks.map fun m ↦ (m,path)

def third : List ℕ := [7,11,21,26,28,38,41,44,49,50]

/-- Ordered triples with repetition, including all diagonals. -/
def check (entries : List Entry) : Bool :=
  entries.all fun x ↦ entries.all fun y ↦ entries.all fun z ↦
    if x.1 ||| y.1 ||| z.1 = x.1 ^^^ y.1 ^^^ z.1 then
      descend x.1 y.1 z.1 x.2 y.2 z.2
    else true

def Projects (n : ℕ) (entries : List Entry) : Prop :=
  ∀ x ∈ entries, ∀ y ∈ entries, ∀ z ∈ entries,
    weak n x.1 y.1 z.1 → compatible x y z

theorem check_sound {n : ℕ} {entries : List Entry}
    (range_ok : entries.all (fun x ↦ decide (x.1 < 2^n)) = true)
    (checked : check entries = true) : Projects n entries := by
  simp only [List.all_eq_true, decide_eq_true_eq] at range_ok
  simp only [check,List.all_eq_true] at checked
  intro x hx y hy z hz h
  have he := (weak_mask (range_ok x hx) (range_ok y hy) (range_ok z hz)).mp h
  simpa only [he, ite_true, compatible] using checked x hx y hy z hz

end Shannon.Seeds
