module

public import Petals.Layers

/-!
# A partial-column test for five petals

Track the total number of zeros, and the largest positive and negative
labels. The absolute value of a label is one plus its number of zeros.
If the two maxima tie, the distinct masks require an extra site.
-/

@[expose] public section
namespace Shannon.Petals.Five
open Mask Finset

inductive Letter
  | one | two | three | p5 | m5 | p7 | m7 | p8 | m8
  deriving DecidableEq, Inhabited

namespace Letter

def masks : Letter → Finset (Mask 9)
  | one => full 9 1
  | two => full 9 2
  | three => full 9 3
  | p5 => pos5
  | m5 => neg5
  | p7 => pos7
  | m7 => neg7
  | p8 => pos8
  | m8 => neg8

def weight : Letter → ℕ
  | one => 9
  | two => 36
  | three => 84
  | p5 => 81
  | m5 => 45
  | p7 | m7 => 18
  | p8 | m8 => 4

def zeros : Letter → ℕ
  | one => 1
  | two => 2
  | three => 3
  | p5 | m5 => 5
  | p7 | m7 => 7
  | p8 | m8 => 8

def negative : Letter → Bool
  | m5 | m7 | m8 => true
  | _ => false

def up (x : Letter) : ℕ := if x.negative then 0 else x.zeros + 1
def down (x : Letter) : ℕ := if x.negative then x.zeros + 1 else 0

@[simp] lemma card (x : Letter) : x.masks.card = x.weight := by
  cases x <;> simp [masks,weight] <;> decide

lemma layer (x : Letter) : Layer 5 9 x.zeros x.masks := by
  cases x
  · exact full_layer _ (r := 1) (by decide)
  · exact full_layer _ (r := 2) (by decide)
  · exact full_layer _ (r := 3) (by decide)
  · exact pos5_layer
  · exact neg5_layer
  · exact pos7_layer
  · exact neg7_layer
  · exact pos8_layer
  · exact neg8_layer

lemma apart {x y : Letter} (h : x.up = y.down) (hp : 0 < x.up) :
    Disjoint x.masks y.masks := by
  cases x <;> cases y <;> simp [up,down,negative,zeros] at h hp
  · exact disjoint5
  · exact disjoint7
  · exact disjoint8

end Letter

structure Column where
  total : ℕ
  high : ℕ
  low : ℕ

namespace Column

def add (c : Column) (l : Letter) : Column :=
  ⟨l.zeros + c.total, max l.up c.high, max l.down c.low⟩

def needed (c : Column) :=
  if c.high = c.low then c.high else max c.high c.low - 1

def fits (d : ℕ) (c : Column) : Bool := d * c.needed ≤ c.total

def tally (x : Fin 5 → Letter) (I : Finset (Fin 5)) : Column :=
  ⟨∑ i ∈ I, (x i).zeros, I.sup (fun i => (x i).up), I.sup (fun i => (x i).down)⟩

lemma tally_insert (x : Fin 5 → Letter) {i : Fin 5} {I : Finset (Fin 5)} (hi : i ∉ I) :
    tally x (insert i I) = (tally x I).add (x i) := by
  simp [tally,add,sum_insert hi,sup_insert]

variable {x : Fin 5 → Letter} {z : Fin 5 → Mask 9}

private lemma needs (hz : ∀ i, z i ∈ (x i).masks) (I : Finset (Fin 5)) :
    (tally x I).needed ≤ (sites z).card := by
  have hc (i) := (x i).layer.size _ (hz i)
  have h (i) : (x i).zeros ≤ (sites z).card := by
    rw [← hc]
    exact card_le_card (Mask.sub z i)
  unfold needed tally
  dsimp
  split
  · next he =>
    obtain hi|hi := I.eq_empty_or_nonempty
    · simp [hi]
    obtain ⟨i,_,hi'⟩ := I.exists_mem_eq_sup hi (fun i => (x i).up)
    obtain ⟨j,_,hj'⟩ := I.exists_mem_eq_sup hi (fun i => (x i).down)
    rw [hi']
    rw [hi',hj'] at he
    by_contra! bad
    have hp : 0 < (x i).up := Nat.zero_lt_of_lt bad
    have ne := disjoint_iff_ne.mp (Letter.apart he hp) _ (hz i) _ (hz j)
    have hu : (sites z).card ≤ (x i).zeros := by
      unfold Letter.up at bad; split at bad <;> omega
    have hl : (sites z).card ≤ (x j).zeros := by
      rw [he] at bad
      unfold Letter.down at bad; split at bad <;> omega
    exact ne ((eq_of_subset_of_card_le (Mask.sub z i) (hu.trans_eq (hc i).symm)).trans
      (eq_of_subset_of_card_le (Mask.sub z j) (hl.trans_eq (hc j).symm)).symm)
  · apply Nat.sub_le_iff_le_add.mpr
    refine max_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
    · unfold Letter.up; split <;> simp [h i]
    · unfold Letter.down; split <;> simp [h i]

lemma fits_tally (hz : ∀ i, z i ∈ (x i).masks) (hw : Mask.Weak z) (I : Finset (Fin 5)) :
    fits (I.card-1) (tally x I) := by
  apply decide_eq_true
  apply (Nat.mul_le_mul_left _ (needs hz I)).trans
  exact (hw.mass I).trans_eq (sum_congr rfl fun i _ => (x i).layer.size _ (hz i))

end Column
end Shannon.Petals.Five
