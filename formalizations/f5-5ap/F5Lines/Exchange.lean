module

public import F5Lines.Columns

/-!
# Tests on the active columns

An exchange between two centers forces the two columns to have the same
color. A direct exchange or two exchanges through a third column suffice.
The order test then looks for a mark which should have occurred earlier.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset

abbrev Grid := Row → Column

def rows : List Row := [0, 1, 2, 3, 4]

theorem mem_rows : ∀ i, i ∈ rows := by decide

def points : List (Row × Row) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def score (M : Grid) (i : Row) := ∑ a, rank (M a i)

def charge (M : Grid) (q : Row → ZMod 11) (i : Row) := ∑ a, sign (M a i) * q a

def bit (x : ℕ) : Bool := x % 12 == 8 || x % 12 == 11

def shade (M : Grid) (i : Row) : Bool := bit (score M i + 24 - score M 0)

def swapAt (M : Grid) (a b i j : Row) : Bool :=
  undo (M a i) != undo (M a j) && undo (M a i) == undo (M b j) &&
    undo (M a j) == undo (M b i) &&
    rows.all fun k => k == a || k == b || undo (M k i) == undo (M k j)

def direct (r : ℕ) (M : Grid) (a b : Row) : Bool :=
  points.any fun p => decide (p.1.val < r) && decide (p.2.val < r) &&
    swapAt M a b p.1 p.2

def near (r : ℕ) (M : Grid) (a b : Row) : Bool :=
  direct r M a b || rows.any fun k => direct r M a k && direct r M k b

/-- A mark in b is preceded by a nonblank in a of the same color.
This is forbidden for the opposite sign, and also if there are three
copies of the marked sign. -/
def conflict (r : ℕ) (M : Grid) : Bool :=
  rows.reverse.any fun b => rows.any fun i => flag (M b i) &&
    rows.any fun a => decide (a < b) && undo (M a i) != 0 && near r M a b &&
      (undo (M a i) != undo (M b i) || rows.any fun k =>
       k != a && k != b && undo (M k i) == undo (M b i) && near r M b k)

def excluded (r : ℕ) (M : Grid) : Bool :=
  rows.any fun i => decide (i.val < r) && (rows.any fun j => decide (r ≤ j.val) &&
    rows.all fun a => undo (M a i) == undo (M a j))

def mismatch (r : ℕ) (M : Grid) : Bool :=
  rows.any fun i => decide (i.val < r) && score M i % 12 != score M 0 % 12

def mixed (M : Grid) : Bool := shade M 2 != shade M 3 || shade M 2 != shade M 4

def finish (r : ℕ) (M : Grid) : Bool :=
  mismatch r M || excluded r M || (r == 2 && mixed M) || conflict r M

/-- Necessary conditions inherited from the full words. -/
structure Admissible (r : ℕ) (M : Grid) (q : Row → ZMod 11) : Prop where
  ranks : ∀ i : Row, i.val < r → score M i % 12 = score M 0 % 12
  checks : ∀ i : Row, i.val < r → charge M q i = charge M q 0
  plain : ∀ i j : Row, i.val < r → r ≤ j.val → (∀ a, undo (M a i) = undo (M a j)) → False
  order : ∀ i b a, flag (M b i) = true → a < b → undo (M a i) ≠ 0 → q a = q b →
    undo (M a i) = undo (M b i) ∧
      ∀ k, k ≠ a → k ≠ b → undo (M k i) = undo (M b i) → q b ≠ q k

variable {r : ℕ} {M : Grid} {q : Row → ZMod 11}

private theorem sign_eq {x y : F} (h : undo x = undo y) : sign x = sign y := by
  unfold sign
  rw [h]

private theorem sign_inj : ∀ x y, sign x = sign y → undo x = undo y := by decide +kernel

private theorem direct_eq (h : Admissible r M q) {a b} (e : direct r M a b = true) :
    q a = q b := by
  by_cases hab : a = b
  · rw [hab]
  simp only [direct, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    swapAt, bne_iff_ne, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at e
  obtain ⟨⟨i, j⟩, _, ⟨hi, hj⟩, ⟨⟨hne, h₁⟩, h₂⟩, hrest⟩ := e
  have he := (h.checks i hi).trans (h.checks j hj).symm
  have he' : ∑ k, (sign (M k i) - sign (M k j)) * q k = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr he
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_erase.mpr
    ⟨Ne.symm hab, mem_univ b⟩)] at he'
  have h₃ : ∑ k ∈ (univ.erase a).erase b, (sign (M k i) - sign (M k j)) * q k = 0 := by
    apply sum_eq_zero
    intro k hk
    simp only [mem_erase] at hk
    rw [sign_eq (((hrest k (mem_rows k)).resolve_left (not_or.mpr ⟨hk.2.1, hk.1⟩))),
      sub_self, zero_mul]
  rw [h₃, add_zero, ← sign_eq h₁, ← sign_eq h₂] at he'
  have hv : (sign (M a i) - sign (M a j)) * (q a - q b) = 0 := by
    rw [mul_sub, sub_eq_add_neg _ (_ * _), ← neg_mul, neg_sub]
    exact he'
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    (sub_ne_zero.mpr fun eg => hne (sign_inj _ _ eg)))

private theorem near_eq (h : Admissible r M q) {a b} (e : near r M a b = true) :
    q a = q b := by
  simp only [near, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at e
  rcases e with h'|⟨k, _, h₁, h₂⟩
  · exact direct_eq h h'
  · exact (direct_eq h h₁).trans (direct_eq h h₂)

theorem no_conflict (h : Admissible r M q) (e : conflict r M = true) : False := by
  simp only [conflict, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq, Bool.or_eq_true] at e
  obtain ⟨b, _, i, _, hf, a, _, ⟨⟨hlt, hn⟩, hd⟩, hk⟩ := e
  obtain ⟨he, hu⟩ := h.order i b a hf hlt hn (near_eq h hd)
  obtain ⟨k, _, ⟨⟨hka, hkb⟩, hl⟩, hd'⟩ := hk.resolve_left (not_not.mpr he)
  exact hu k hka hkb hl (near_eq h hd')

theorem result (h : Admissible r M q) (e : finish r M = true) : r = 2 ∧ mixed M = true := by
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  rcases e with ((hm|he)|h')|hf
  · simp only [mismatch, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hm
    obtain ⟨i, _, hi, hn⟩ := hm
    exact (hn (h.ranks i hi)).elim
  · simp only [excluded, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at he
    obtain ⟨i, _, hi, j, _, hj, he⟩ := he
    exact (h.plain i j hi hj (fun k => he k (mem_rows k))).elim
  · exact h'
  · exact (no_conflict h hf).elim

end Shannon.Lines.Mark
