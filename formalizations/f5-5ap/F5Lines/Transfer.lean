module

public import F5Lines.Roles

/-!
# The eighteen cells of the transfer

The first eight cells have output zero. The next six have output one
with coarse letter 0 and are refined by the four nonzero digits. The
last four have output one with nonzero coarse letter.
-/

@[expose] public section
namespace Shannon.Lines.Table

abbrev Cell := Fin 18

def role : Cell → D :=
  ![0, 0, 1, 1, 2, 2, 3, 3, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3]

def input (i : Cell) : Bool := i.val < 4 || 10 ≤ i.val

def last : Cell → F :=
  ![1, 4, 1, 4, 1, 4, 1, 4, 0, 0, 1, 4, 2, 3, 1, 4, 2, 3]

def out (i : Cell) : Bool := decide (8 ≤ i.val)

def inner (i : Cell) : F := if 14 ≤ i.val then last i else 0

def fine : Cell → D :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 3, 0, 0, 0, 0]

def valid (x : Row → Cell) : Prop :=
  Z (last ∘ x) → bitRel (input ∘ x) → roles (role ∘ x) →
  bitRel (out ∘ x) ∧
    (ones (out ∘ x) = 0 → Flat x) ∧
    (ones (out ∘ x) = 5 →
      coarse (inner ∘ x) ∧
      (zeros (inner ∘ x) = 0 → Flat (inner ∘ x) → Flat x) ∧
      (zeros (inner ∘ x) = 5 → Z ((digit ∘ fine) ∘ x) ∧ (Flat (fine ∘ x) → Flat x)))

def bitsOK (n : ℕ) := n != 2 && n != 4

def fast (x : Row → Cell) : Bool :=
  let r := role ∘ x
  let u := inner ∘ x
  let n := tally fun i => (out (x i)).toNat
  let k := tally fun i => if u i = 0 then 1 else 0
  !(zero (last ∘ x)) || !(bitsOK (tally fun i => (input (x i)).toNat)) ||
    !(same r || mixedB r) ||
    bitsOK n && (n != 0 || same x) &&
      (n != 5 || zero u && (k == 0 || k == 2 || k == 5) &&
        (k != 0 || !(same u) || same x) &&
        (k != 5 || zero ((digit ∘ fine) ∘ x) && (!(same (fine ∘ x)) || same x)))

theorem sound {x : Row → Cell} (h : fast x) : valid x := by
  have bn (p : Bool) : (!p) = true ↔ ¬p = true := by cases p <;> decide
  simp only [fast, bitsOK, Bool.or_eq_true, Bool.and_eq_true, bn,
    zero_iff, same_iff, mixed_iff, bne_iff_ne, beq_iff_eq, tally, Function.comp_apply] at h
  simp only [valid, roles, coarse, bitRel, ones, zeros, Fin.sum_univ_five, Function.comp_apply]
  simp only [imp_iff_not_or, and_assoc, or_assoc, ne_eq] at h ⊢
  exact h

set_option maxHeartbeats 30000000 in
private theorem finite : multisets fast = true := by
  simp only [multisets, fast, tally, mixedB, zero, same, Function.comp_apply, Matrix.cons_val]
  decide +kernel

theorem valid_all (x : Row → Cell) : valid x := by
  have h := sound (test finite x)
  have one (f : Cell → Bool) : ones (f ∘ x ∘ Tuple.sort x) = ones (f ∘ x) :=
    Equiv.sum_comp (Tuple.sort x) fun i => (f (x i)).toNat
  have zero : zeros (inner ∘ x ∘ Tuple.sort x) = zeros (inner ∘ x) :=
    Equiv.sum_comp (Tuple.sort x) fun i => if inner (x i) = 0 then (1:ℕ) else 0
  simpa only [valid, coarse, bitRel, roles, z_perm, one, zero, mixed_perm,
    flat_perm, flat_sort] using h

end Shannon.Lines.Table
