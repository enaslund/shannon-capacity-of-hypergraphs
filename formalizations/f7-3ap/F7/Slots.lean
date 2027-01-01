module

public import F7.Free

/-!
# Slots in a switch

A reserved row, a column of either base and a vacant position all use
the same interface. A label of 5 in a column returns the entire column.
For each slot we isolate a single exceptional midpoint. Keeping the
ordinary successor rules it out. At base 4 a second protection is
available from the transformed pairs at vertex 12.
-/

@[expose] public section
namespace Shannon.Seven
open E

lemma ap_reverse {x y z : Word} (h : ap x y z) : ap z y x := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> exact h
  | cons a x ih =>
    cases y <;> cases z
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact ⟨(add_comm _ _).trans h.1, ih h.2⟩

inductive Slot
  | front
  | col (high : Bool)
  | idle
  deriving DecidableEq

namespace Slot

def base : Slot → ℕ
  | .col false => 0
  | _ => 4

def ids : Slot → List ℕ
  | .front => labels 6
  | .col _ => List.range 5
  | .idle => [0]

def fixed : Slot → ℕ → Set Word
  | .front, d => band (frontAtoms d)
  | .col b, d => (columnAtom (base (.col b)) d).cell
  | .idle, _ => {[]}

def index : Slot → ℕ
  | .front => 6
  | .col b => if b then 13 else 12
  | .idle => 0

def space (s : Slot) : Set Word :=
  if s = idle then {[]} else pool s.index

def returns : Slot → ℕ → Bool
  | .col _, d => d == 5
  | _, _ => false

def legal (s : Slot) (d : ℕ) := decide (d ∈ s.ids) || s.returns d
def actual (s : Slot) (d : ℕ) := if s.returns d then s.ids else [d]
def full (s : Slot) (d : ℕ) := if s.returns d then s.space else s.fixed d

def high : Slot → ℕ → Bool
  | .front, d => d == 0
  | .col _, d => d == 4
  | .idle, _ => false

def left : Slot → ℕ | .front => 1 | _ => 0
def right : Slot → ℕ | .front => 3 | _ => 1

def special (s : Slot) (x z : ℕ) : Bool :=
  (x == s.left && z == s.right) || (x == s.right && z == s.left)

/-- A protected fixed label cannot be the midpoint of its special triple. -/
def kept (s : Slot) (d : ℕ) : Set Word :=
  {y | y ∈ s.full d ∧ (s.high d → ∀ i k, s.special i k →
    ∀ x ∈ s.fixed i, ∀ z ∈ s.fixed k, ¬ ap x y z)}

def mark (s : Slot) : Atom :=
  ⟨if s = front then [3,2] else [3], if s = front then 2 else 3, 8⟩

def rel (s : Slot) (y x z : ℕ) : Bool :=
  match s with
  | .front => frontRel y x z
  | .col _ => decide ((x : F) + z = y + (y : F))
  | .idle => true

variable {s : Slot} {d i j k : ℕ} {x y z : Word}

lemma col_space (b : Bool) : (col b).space = band (columns (col b).base) := by
  cases b <;> rfl

lemma col_mem {b : Bool} :
    x ∈ (col b).space ↔ ∃ i ∈ (col b).ids, x ∈ (col b).fixed i := by
  rw [col_space]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ⟨a, ha, hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩

lemma inside (hi : i ∈ s.ids) : s.fixed i ⊆ s.space := by
  cases s with
  | idle => exact Set.Subset.rfl
  | col b => exact fun _ h => col_mem.mpr ⟨i, hi, h⟩
  | front =>
    change _ ⊆ pool 6
    rw [pool_eq (by decide)]
    exact front_inside hi

lemma mem_full (hd : s.legal d) (hx : x ∈ s.full d) :
    ∃ i ∈ s.actual d, i ∈ s.ids ∧ x ∈ s.fixed i := by
  unfold actual full at *
  split at hx
  next h =>
    rw [ite_eq_left h]
    cases s with
    | col b =>
      obtain ⟨i, hi, ht⟩ := col_mem.mp hx
      exact ⟨i, hi, hi, ht⟩
    | _ => contradiction
  next h =>
    rw [ite_eq_right h]
    exact ⟨d, by simp, of_decide_eq_true ((Bool.or_eq_true _ _).mp hd |>.resolve_right h), hx⟩

lemma full_inside (hd : s.legal d) : s.full d ⊆ s.space := by
  intro x hx
  obtain ⟨i, _, hi, ht⟩ := mem_full hd hx
  exact inside hi ht

lemma obstruction (hi : i ∈ s.ids) (hj : j ∈ s.ids) (hk : k ∈ s.ids)
    (hx : x ∈ s.fixed i) (hy : y ∈ s.fixed j) (hz : z ∈ s.fixed k)
    (p : ap x y z) : s.rel j i k := by
  cases s with
  | idle => rfl
  | front => exact front_obstruction hi hj hk hx hy hz p
  | col b =>
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    obtain ⟨_, _, rfl⟩ := hz
    have e : (i : F) - 1 + (k - 1) = (j - 1) + (j - 1) := p.1
    apply decide_eq_true
    linear_combination e

lemma mark_high (h : s.high d) : s.full d = s.mark.cell := by
  cases s with
  | idle => contradiction
  | front =>
    have hd : d = 0 := by simpa [high] using h
    subst d
    exact front_short (by decide : 0 < 7)
  | col b =>
    have hd : d = 4 := by simpa [high] using h
    subst d
    rfl

lemma mark_nonzero (s : Slot) : s.mark.c ≠ 0 := by cases s <;> simp [mark] <;> decide

private lemma cross (s : Slot) (hs : s ≠ idle)
    (hx : x ∈ s.fixed s.left) (hz : z ∈ s.fixed s.right)
    (p : ap x (s.mark.put y) z) :
    ∃ u ∈ state s.base, ∃ v ∈ state (s.base+1), ZeroSum u y v := by
  cases s with
  | idle => contradiction
  | front =>
    change x ∈ band (frontAtoms 1) at hx
    change z ∈ band (frontAtoms 3) at hz
    rw [front_short (by decide)] at hx hz
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨u, hu, v, hv, Signed.transfer (a := 3) (b := 2) (by decide) (by decide) p.2.2⟩
  | col b =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨u, hu, v, hv, Signed.transfer (a := 1) (b := 3) (by decide) (by decide) p.2⟩

lemma protected_at (hd : s.high d) {r : ℕ} (hr : Q s.base r (s.base + 1)) :
    s.mark.on (state r) ⊆ s.kept d := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(mark_high hd).symm ▸ (show s.mark.put w ∈ s.mark.cell from
    ⟨_, state_free hw, rfl⟩), ?_⟩
  intro _ i k he x hx z hz p
  have hs : s ≠ idle := by rintro rfl; contradiction
  have c : ∃ u ∈ state s.base, ∃ v ∈ state (s.base+1), ZeroSum u w v := by
    simp only [special, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cross s hs hx hz p
    · exact cross s hs hz hx (ap_reverse p)
  obtain ⟨u, hu, v, hv, e⟩ := c
  exact Q.exclude hr hu.1 hw.1 hv.1 e

end Slot
end Shannon.Seven
