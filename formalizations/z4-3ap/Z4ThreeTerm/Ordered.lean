module

public import Z4ThreeTerm.Masks
public import Z4ThreeTerm.Ranks
import Mathlib.Algebra.BigOperators.Fin

/-!
# The eight-coordinate construction

At parity p the high masks form a union of cosets of a binary subspace.
The difference of two high masks depends on their cosets and the XOR of
their coefficient vectors. This lets us check the rank condition once
for every such XOR instead of checking every pair of coefficient vectors.
-/

@[expose] public section

namespace Z4ThreeTerm.Ordered
open Finset

structure Row where
  label : ℕ
  cols : List ℕ
  extra : List ℕ

def Row.width (s : Row) := 2 ^ s.cols.length
def Row.count (s : Row) := s.extra.length + 1
def Row.shift (s : Row) (i : ℕ) := (0 :: s.extra)[i]?.getD 0
def Row.high (s : Row) (u i : ℕ) := linear s.cols u ^^^ s.shift i

structure Table where
  rows : List Row

namespace Table
variable (t : Table)

def row (p : ℕ) := t.rows[p]?.getD ⟨0, [], []⟩

/-- Pack the ranks for repeated lookups at midpoint parities. The check
below also compares each field with the corresponding original rank. -/
def labels := t.rows.foldr (fun s z => s.label + (z <<< 8)) 0

def label (p : ℕ) := get 8 t.labels p

def eval (b : ℕ) := ((List.range 256).map fun p =>
  (t.row p).width * (t.row p).count * b ^ t.label p).sum

def check (p : ℕ) : Bool :=
  let s := t.row p
  (s.label == t.label p) && (decide (t.label p ≤ 118) && every (fun d => every (fun i =>
    decide (s.high d i < 256) && every (fun j =>
      decide ((d = 0 ∧ i = j) ∨ t.label p < t.label (p ^^^ (s.high d i ^^^ s.shift j))))
      s.count) s.count) s.width)

def valid := segment t.check 0 256

abbrev Letter := (p : Fin 256) × Fin (t.row p).width × Fin (t.row p).count

def rank (x : t.Letter) := t.label x.1
def high (x : t.Letter) := (t.row x.1).high x.2.1 x.2.2
def encode (x : t.Letter) : Fin 8 → ZMod 4 := block x.1 (t.high x)

theorem generating (b : ℕ) : ∑ x, b ^ t.rank x = t.eval b := by
  rw [Fintype.sum_sigma]
  simp only [rank, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  let f (p : ℕ) := (t.row p).width * (t.row p).count * b ^ t.label p
  change ∑ i : Fin 256, f i.val = _
  rw [Fin.sum_univ_eq_sum_range f 256]
  simpa only [List.toFinset_range, eval, f] using List.sum_toFinset f (List.nodup_range (n := 256))

theorem size : Fintype.card t.Letter = t.eval 1 := by simpa using t.generating 1

variable {t}

private theorem facts (ht : t.valid) (p : Fin 256) :
    t.label p ≤ 118 ∧ ∀ d < (t.row p).width, ∀ i < (t.row p).count,
      (t.row p).high d i < 256 ∧ ∀ j < (t.row p).count,
        (d = 0 ∧ i = j) ∨
          t.label p < t.label (p ^^^ ((t.row p).high d i ^^^ (t.row p).shift j)) := by
  have h := cover ht p p.isLt
  simp only [check, every_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem bound (ht : t.valid) (x : t.Letter) : t.high x < 256 :=
  ((facts ht x.1).2 _ x.2.1.isLt _ x.2.2.isLt).1

theorem monotone (ht : t.valid) (x y z : t.Letter)
    (he : t.encode x + t.encode z = t.encode y + t.encode y) :
    t.rank x ≤ t.rank y ∧ (t.rank x = t.rank y → x = z) := by
  obtain ⟨hp, hq⟩ := block_rule (d := 8) x.1.isLt z.1.isLt y.1.isLt (bound ht x) (bound ht z) he
  obtain ⟨p, u, i⟩ := x
  obtain ⟨q, v, j⟩ := z
  have e : p = q := Fin.ext hp
  subst q
  have hd : u.val ^^^ v.val < (t.row p).width := Nat.xor_lt_two_pow u.isLt v.isLt
  rcases ((facts ht p).2 _ hd _ i.isLt).2 _ j.isLt with ⟨hu, hi⟩ | lt
  · obtain rfl := Fin.ext (xor_cancel.mp hu) (a := u) (b := v)
    obtain rfl := Fin.ext hi (a := i) (b := j)
    simp [rank, hq, Nat.xor_assoc]
  · have h : t.label p < t.rank y := by
      rw [rank, hq, Nat.xor_assoc]
      simp only [high, Row.high]
      rw [exchange, ← linear_xor]
      simpa only [Row.high, Nat.xor_assoc] using lt
    exact ⟨h.le, fun e => (h.ne e).elim⟩

theorem blocks (ht : t.valid) (m : ℕ) :
    t.eval 1 ^ m ≤ (m * 118 + 1) * r (m * 8) := by
  rw [← size]
  exact Ranks.all_slices t.rank (fun x => (facts ht x.1).1)
    (Ranks.slice_le t.encode t.rank (monotone ht) m)

theorem digit_le (ht : t.valid) {b m : ℕ} (hb : t.eval 1 ^ m < b) (j : ℕ) :
    t.eval b ^ m / b ^ j % b ≤ r (m * 8) := by
  rw [← size] at hb
  rw [← generating, Ranks.coefficient t.rank hb]
  exact Ranks.slice_le t.encode t.rank (monotone ht) m j

end Table
end Z4ThreeTerm.Ordered
