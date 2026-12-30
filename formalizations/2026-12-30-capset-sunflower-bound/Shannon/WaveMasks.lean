module

public import Shannon.WaveBoard
public import Shannon.ParityHost

@[expose] public section

/-!
# Signed products in arbitrary order

Compress a signed letter and a set of present positions to one label.
An added present position interchanges the positive labels and sends
the center to the first one. The active positions form a finite set,
so the two positive supports can be constructed in different orders.
-/

noncomputable section
namespace Shannon.Axial.Wave.Masks
open Tensor Target Region
open Parity (Digit Word Mask Site)

abbrev Cell := Digit × Word

def turn (i : Digit) : Digit := if i = 1 then 2 else 1

def label (i : Digit) (m : Mask) : Digit :=
  if m = ∅ then i
  else if m.card % 2 = 1 then turn i else turn (turn i)

variable {D : Parity.Board} {J : Mask} {h : ℝ} {j : ℕ} {V : Global cap}

lemma label_zero {i m} : label i m = 0 ↔ i = 0 ∧ m = ∅ := by
  by_cases e : m = ∅
  · simp [label,e]
  simp [label,e,turn]
  split_ifs <;> decide

lemma next (i : Digit) (hj : j ∉ J) :
    label i (insert j J) = turn (label i J) := by
  by_cases e : J = ∅
  · simp [label,e]
  simp only [label,Finset.insert_nonempty,Finset.card_insert_of_notMem hj,
    e,ite_false,Finset.Nonempty.ne_empty]
  by_cases t : J.card % 2 = 1
  · rw [ite_eq_right (by omega : (J.card+1)%2 ≠ 1),ite_eq_left t]
  · rw [ite_eq_left (by omega : (J.card+1)%2 = 1),ite_eq_right t]
    fin_cases i <;> rfl

def field (D : Parity.Board) (J : Mask) : Host Word :=
  ⟨fun x y z => ∀ i ∈ J, Site.reads (D i).trit (x i) (y i) (z i), (Parity.arena D J).w⟩

private lemma rotate {x y z} (e : (field D J).H x y z) : (field D J).H y z x :=
  fun i hi => (by unfold Site.reads C3 S2 Parity.bit; decide :
    ∀ t a b c, Site.reads t a b c → Site.reads t b c a) _ _ _ _ (e i hi)

private lemma agree {x y z : Cell} (r : Ak 2 x.1 y.1 z.1) (e : (field D J).H x.2 y.2 z.2)
    (hx : label x.1 (Parity.mask J x.2) = 0) :
    label y.1 (Parity.mask J y.2) = label z.1 (Parity.mask J z.2) := by
  obtain ⟨s,t⟩ := label_zero.mp hx
  rw [(by unfold Ak; decide :
    ∀ i j k, Ak 2 i j k → i = 0 → j = k) _ _ _ r s]
  congr 1
  ext i
  by_cases hi : i ∈ J
  · have u : x.2 i = 2 := by
      by_contra hn
      exact Finset.notMem_empty i (t ▸ (show i ∈ Parity.mask J x.2 from
        Finset.mem_filter.mpr ⟨hi,hn⟩))
    have a := e i hi
    rw [u] at a
    simpa only [Parity.mask,Finset.mem_filter,hi,true_and] using
      (by unfold Site.reads C3 S2 Parity.bit; decide :
        ∀ t i j, Site.reads t 2 i j → (i ≠ 2 ↔ j ≠ 2)) _ _ _ a
  · simp [Parity.mask,hi]

def rack (h : ℝ) (D : Parity.Board) (J : Mask) : Board Cell Digit 1 where
  host := prod (Board.start 1 h).host (field D J)
  key x := label x.1 (Parity.mask J x.2)
  origin := (0,fun _ => 2)
  zero := by simp [Parity.mask,label]
  weight := by simp [prod,Board.start,field,Parity.arena,Site.mass]
  diag x := ⟨Ak_diag _ _,fun i _ => Parity.refl D J x.2 i⟩
  rigid x y z e := by
    have rot : ∀ i j k, Ak 2 i j k → Ak 2 j k i := by unfold Ak; decide
    exact ⟨agree (x := x) (y := y) (z := z) e.1 e.2,
      agree (x := y) (y := z) (z := x) (rot _ _ _ e.1) (rotate e.2),
      agree (x := z) (y := x) (z := y) (rot _ _ _ (rot _ _ _ e.1)) (rotate (rotate e.2))⟩

abbrev Earn (V : Global cap) (h : ℝ) (D : Parity.Board) (J : Mask) (i : Digit) :=
  (rack h D J).Earn V (· == i)

lemma initial (V : Global cap) (D : Parity.Board) (hh : 0 < h) :
    Earn V h D ∅ 1 h ∧ Earn V h D ∅ 2 h := by
  constructor
  · exact point (x := (1,fun _ => 2)) (by simp [rack,Parity.mask,label]) hh
      (by simp [rack,prod,field,Board.start,Parity.arena])
  · exact point (x := (2,fun _ => 2)) (by simp [rack,Parity.mask,label]) hh
      (by simp [rack,prod,field,Board.start,Parity.arena])

lemma payment (V : Global cap) (D : Parity.Board) (J : Mask) (hh : 0 < h) :
    Nonempty (Cost (rack h D J).host V (A V 1 h h * Parity.bill V D J)) := by
  obtain ⟨G,f,e,r,w⟩ := Parity.realize V D J
  exact ⟨(Cost.sign V one_pos hh).product (D := _) (E := field D J) ⟨G,e,f,r,w⟩⟩

end Shannon.Axial.Wave.Masks
