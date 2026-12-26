module

public import Shannon.Orders
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic

@[expose] public section

/-!
# Six and seven binary coordinates

A path records one child choice at each quotient, from the root down.
A list of masks with a common path denotes an independent sum. Masks
stored in the lists of cells encode the positions of ones. The six-bit
input table is complemented once on loading its zero masks.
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

inductive Choice
  | A (i : Fin 3)
  | S (i : Fin 2)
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

/-- The four roles of H admit the tree A(0,S(1,2),3). -/
def B : Fin 4 → Entry
  | 0 => (0,[A 0])
  | 1 => (1,[A 1,S 0])
  | 2 => (2,[A 1,S 1])
  | 3 => (3,[A 2])

lemma B_projection : ∀ i j k, H i j k → compatible (B i) (B j) (B k) := by
  unfold H compatible
  decide +kernel

def row (path : Trail) (masks : List ℕ) : List Entry :=
  masks.map fun m ↦ (m,path)

def third : List ℕ := [7,11,21,26,28,38,41,44,49,50]

def six : List Entry :=
  let masks :=
    row [shell 0,S 0] [1,2,4,8,16,32] ++
    row [shell 0,S 1] [0] ++
    row [shell 1] [63] ++
    row [shell 2] third ++
    row [shell 3] (third.map (fun i ↦ 63 ^^^ i))
  masks.map fun x ↦ (63 ^^^ x.1, x.2)

def seven : List Entry :=
  row [A 0,S 0] [63,95,111,119,123,125,126] ++
  row [A 1,S 0] [5,9,10,18,20] ++
  row [A 1,S 1,disjoint 1,S 0] [32] ++
  row [A 1,S 1,disjoint 1,S 1] [39,46,51,57,60,101,105,106,114,116] ++
  row [A 2,S 0] [3,6,12,17,24] ++
  row [A 2,S 1,disjoint 1,S 0] [64] ++
  row [A 2,S 1,disjoint 1,S 1] [75,77,85,86,90,99,102,108,113,120] ++
  row [A 0,S 1] [127] ++
  row [A 1,S 1,disjoint 0] [71,78,83,89,92] ++
  row [A 2,S 1,disjoint 0] [43,45,53,54,58]

def zeroCount (n m : ℕ) : ℕ :=
  ((List.range n).filter fun j ↦ !(m.testBit j)).length

theorem six_shape : six.length = 28 ∧ (six.map Prod.fst).Nodup ∧
    six.all (fun x ↦ decide (x.1 < 2^6)) = true ∧
    six.map (fun x ↦ zeroCount 6 x.1) =
      List.replicate 6 1 ++ [0,6] ++ List.replicate 20 3 := by
  decide +kernel

theorem seven_shape : seven.length = 50 ∧ (seven.map Prod.fst).Nodup ∧
    seven.all (fun x ↦ decide (x.1 < 2^7)) = true := by
  decide +kernel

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

set_option maxHeartbeats 4000000 in
theorem six_projection : Projects 6 six :=
  check_sound six_shape.2.2.1 (by decide +kernel)

set_option maxHeartbeats 12000000 in
theorem seven_projection : Projects 7 seven :=
  check_sound seven_shape.2.2 (by decide +kernel)


/-! ### Alternative inner splittings on H -/

namespace Extra

abbrev Tree := List Entry

def leaf (i : ℕ) : Tree := [(i,[])]

def sum (i j : ℕ) : Tree := row [] [i,j]

def sun (a b : Tree) : Tree :=
  a.map (prepend (.S 0)) ++ b.map (prepend (.S 1))

def add (i : ℕ) (b : Tree) : Tree :=
  (leaf i).map (prepend (.disjoint 0)) ++ b.map (prepend (.disjoint 1))

def root (i : ℕ) (b c : Tree) : Tree :=
  (leaf i).map (prepend (.A 0)) ++ b.map (prepend (.A 1)) ++ c.map (prepend (.A 2))

def J := root 1 (sun (sun (leaf 2) (leaf 4)) (leaf 7)) (sun (sum 3 6) (sum 0 5))

def I := root 1 (sun (sum 3 4) (leaf 7)) (sun (sun (leaf 2) (leaf 6)) (sum 0 5))

def L := sun (sum 6 8) (sum 0 14)
def F := sun (sun (leaf 5) (leaf 13)) (leaf 11)
def G := sun (sun (leaf 4) (leaf 12)) (leaf 9)
def D := sun (sum 7 10) (leaf 15)

def W₀ := root 3 (sun L F) (sun G (add 1 (sun (sum 7 10) (sum 2 15))))
def W₁ := root 3 (sun G (add 1 D)) (sun L (add 2 F))

/-- The equal weights on the last two H roles permit their exchange. -/
def exchange (i : Fin 4) : Fin 4 := if i = 2 then 3 else if i = 3 then 2 else i

theorem exchange_H : ∀ i j k, H i j k ↔ H (exchange i) (exchange j) (exchange k) := by
  unfold H
  decide +kernel

/-- The index runs over H times n binary positions, last digit fastest. -/
def role (n i : ℕ) : Fin 4 := ⟨(i / 2^n) % 4, Nat.mod_lt _ (by decide)⟩

def start (swapH : Bool) (q : Fin 4) : Fin 3 :=
  let i := if swapH then exchange q else q
  if i = 0 then 0 else if i = 3 then 2 else 1

/-- The actual zero set, with position zero varying fastest. -/
def cell (n : ℕ) (swapH : Bool) (i : ℕ) : Orders.Cell ℕ :=
  (start swapH (role n i), (Finset.range n).filter fun j ↦ bit i j = 0)

def target (n : ℕ) (swapH mark : Bool) (i : ℕ) : Fin 3 :=
  Orders.label (if mark then some 0 else none) (cell n swapH i)

def positiveSwap (i : Fin 3) : Fin 3 :=
  if i = 0 then 0 else if i = 1 then 2 else 1

theorem swap_A : ∀ i j k,
    Ak 2 i j k ↔ Ak 2 (positiveSwap i) (positiveSwap j) (positiveSwap k) := by
  unfold Ak
  decide +kernel

/-- For ordinary splittings the two outer positive outputs are exchanged. -/
def matchesRole (n : ℕ) (swapH mark : Bool) (x : Entry) : Prop :=
  match x.2 with
  | .A i :: _ => (if mark then i else positiveSwap i) = target n swapH mark x.1
  | _ => False

def complete (n : ℕ) (t : Tree) : Prop :=
  t.length = 4*2^n ∧ (t.map Prod.fst).Nodup ∧
    (List.range (4*2^n)).all (fun i ↦ decide (i ∈ t.map Prod.fst)) = true

/-- Both the projection and the supports of the three outer sets are
checked. A complete listing of cells rules out lost or repeated terms. -/
structure Valid (n : ℕ) (swapH mark : Bool) (t : Tree) : Prop where
  complete : complete n t
  supports : ∀ x ∈ t, matchesRole n swapH mark x
  projection : ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t,
    H (role n x.1) (role n y.1) (role n z.1) →
    weak n x.1 y.1 z.1 → compatible x y z

private def test (n : ℕ) (swapH mark : Bool) (t : Tree) : Bool :=
  t.all fun x ↦
    (match x.2 with
      | .A i :: _ => decide ((if mark then i else positiveSwap i) = target n swapH mark x.1)
      | _ => false) &&
    (t.all fun y ↦ t.all fun z ↦
      let P := H (role n x.1) (role n y.1) (role n z.1)
      let Q := weak n x.1 y.1 z.1
      letI : Decidable P := by unfold P H; infer_instance
      letI : Decidable Q := by unfold Q weak S2; infer_instance
      if P ∧ Q then descend x.1 y.1 z.1 x.2 y.2 z.2 else true)

private theorem test_sound {n : ℕ} {swapH mark : Bool} {t : Tree}
    (hc : complete n t) (he : test n swapH mark t = true) :
    Valid n swapH mark t := by
  simp only [test, List.all_eq_true, Bool.and_eq_true] at he
  refine ⟨hc, ?_, ?_⟩
  · intro x hx
    have hs := (he x hx).1
    unfold matchesRole
    cases h : x.2 with
    | nil => simp [h] at hs
    | cons k r =>
      cases k <;> simp [h] at hs
      exact hs
  · intro x hx y hy z hz hH hw
    simpa only [hH,hw,and_self,ite_true,compatible] using (he x hx).2 y hy z hz

set_option maxHeartbeats 3000000 in
theorem valid_J : Valid 1 false false J := test_sound (by unfold complete; decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem valid_I : Valid 1 true true I := test_sound (by unfold complete; decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem valid_W₀ : Valid 2 true false W₀ := test_sound (by unfold complete; decide +kernel) (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem valid_W₁ : Valid 2 true true W₁ := test_sound (by unfold complete; decide +kernel) (by decide +kernel)

end Extra

end Shannon.Seeds
