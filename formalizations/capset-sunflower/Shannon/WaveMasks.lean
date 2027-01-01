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
  · simp [label, e]
  simp [label, e, turn]
  split_ifs <;> decide

lemma next (i : Digit) (hj : j ∉ J) :
    label i (insert j J) = turn (label i J) := by
  by_cases e : J = ∅
  · simp [label, e]
  simp only [label, Finset.insert_nonempty, Finset.card_insert_of_notMem hj,
    e, ite_false, Finset.Nonempty.ne_empty]
  by_cases t : J.card % 2 = 1
  · rw [ite_eq_right (by omega : (J.card + 1) % 2 ≠ 1), ite_eq_left t]
  · rw [ite_eq_left (by omega : (J.card + 1) % 2 = 1), ite_eq_right t]
    fin_cases i <;> rfl

def field (D : Parity.Board) (J : Mask) : Host Word :=
  ⟨fun x y z => ∀ i ∈ J, Site.reads (D i).trit (x i) (y i) (z i), (Parity.arena D J).w⟩

private lemma rotate {x y z} (e : (field D J).H x y z) : (field D J).H y z x :=
  fun i hi => (by unfold Site.reads C3 S2 Parity.bit; decide :
    ∀ t a b c, Site.reads t a b c → Site.reads t b c a) _ _ _ _ (e i hi)

private lemma agree {x y z : Cell} (r : Ak 2 x.1 y.1 z.1) (e : (field D J).H x.2 y.2 z.2)
    (hx : label x.1 (Parity.mask J x.2) = 0) :
    label y.1 (Parity.mask J y.2) = label z.1 (Parity.mask J z.2) := by
  obtain ⟨s, t⟩ := label_zero.mp hx
  rw [(by unfold Ak; decide :
    ∀ i j k, Ak 2 i j k → i = 0 → j = k) _ _ _ r s]
  congr 1
  ext i
  by_cases hi : i ∈ J
  · have u : x.2 i = 2 := by
      by_contra hn
      exact Finset.notMem_empty i (t ▸ (show i ∈ Parity.mask J x.2 from
        Finset.mem_filter.mpr ⟨hi, hn⟩))
    have a := e i hi
    rw [u] at a
    simpa only [Parity.mask, Finset.mem_filter, hi, true_and] using
      (by unfold Site.reads C3 S2 Parity.bit; decide :
        ∀ t i j, Site.reads t 2 i j → (i ≠ 2 ↔ j ≠ 2)) _ _ _ a
  · simp [Parity.mask, hi]

def rack (h : ℝ) (D : Parity.Board) (J : Mask) : Board Cell Digit 1 where
  host := prod (Board.start 1 h).host (field D J)
  key x := label x.1 (Parity.mask J x.2)
  origin := (0, fun _ => 2)
  zero := by simp [Parity.mask, label]
  weight := by simp [prod, Board.start, field, Parity.arena, Site.mass]
  diag x := ⟨Ak_diag _ _, fun i _ => Parity.refl D J x.2 i⟩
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
  · exact point (x := (1, fun _ => 2)) (by simp [rack, Parity.mask, label]) hh
      (by simp [rack, prod, field, Board.start, Parity.arena])
  · exact point (x := (2, fun _ => 2)) (by simp [rack, Parity.mask, label]) hh
      (by simp [rack, prod, field, Board.start, Parity.arena])

lemma payment (V : Global cap) (D : Parity.Board) (J : Mask) (hh : 0 < h) :
    Nonempty (Cost (rack h D J).host V (A V 1 h h * Parity.bill V D J)) := by
  obtain ⟨G, f, e, r, w⟩ := Parity.realize V D J
  exact ⟨(Cost.sign V one_pos hh).product (D := _) (E := field D J) ⟨G, e, f, r, w⟩⟩

end Shannon.Axial.Wave.Masks

/-!
## Insertion on a signed product

Take the ordered or ternary step on a fresh copy of the factor,
then put it in its designated position in the common product.
-/

namespace Shannon.Axial.Wave.Masks
open Tensor Target Region
open Parity (Digit Word Mask Site)

variable {V : Global cap} {h a b : ℝ} {D : Parity.Board} {J : Mask} {j : ℕ}

def flip (t : Digit) : Bit := if t = 2 then 0 else 1

private lemma change_key (s : Digit) (w : Word) (hj : j ∉ J) (t : Digit) :
    label s (Parity.mask (insert j J) (Function.update w j t)) =
      if flip t = 1 then turn (label s (Parity.mask J w)) else label s (Parity.mask J w) := by
  have e : Parity.mask (insert j J) (Function.update w j t) =
      if t = 2 then Parity.mask J w else insert j (Parity.mask J w) := by
    ext i
    by_cases g : i = j
    · subst i
      split <;> simp_all [Parity.mask]
    · split <;> simp [Parity.mask, g]
  rw [e, flip]
  split
  · rfl
  · exact next _ (fun u => hj (Finset.mem_filter.mp u).1)

private lemma place {γ : Type} (I : Position γ) {diag}
    (f : γ → Digit) (hj : j ∉ J)
    (hd : ∀ i k l, Site.reads (D j).trit (f i) (f k) (f l) → I.host.H i k l)
    (hw : ∀ i, (D j).mass (f i) = I.host.w i)
    (hk : ∀ i, flip (f i) = I.key i)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r, s) → (if r = 1 then turn s else s) = i)
    (X : ((rack h D J).up I diag).Earn V p a) : Earn V h D (insert j J) i a := by
  refine Has.embed X (fun z => (z.2.1, Function.update z.2.2 j (f z.1))) ?_ ?_ ?_
  · rintro ⟨u, s, w⟩ hp
    change (label s (Parity.mask _ _) == i) = true
    rw [beq_iff_eq, change_key _ _ hj, hk]
    exact H _ _ hp
  · rintro ⟨u, r, x⟩ ⟨v, s, y⟩ ⟨w, t, z⟩ _ _ _ ⟨e, g⟩
    refine ⟨hd _ _ _ ?_, e, ?_⟩
    · simpa only [Function.update_self] using g j (Finset.mem_insert_self ..)
    intro i hi
    simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)] using
      g i (Finset.mem_insert_of_mem hi)
  · rintro ⟨u, s, x⟩ _
    simp only [rack, Board.up, prod, field, Parity.arena,
      Finset.prod_insert hj, Function.update_self, hw]
    rw [mul_left_comm]
    congr 2
    apply Finset.prod_congr rfl
    exact fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

private lemma binary (hj : j ∉ J) (e : (D j).trit = false)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r, s) → (if r = 1 then turn s else s) = i)
    (X : ((rack h D J).bit (D j).weight).Earn V p a) : Earn V h D (insert j J) i a := by
  refine place (orderedPos _) ![0, 2] hj ?_ ?_ ?_ H X
  · rw [e]
    unfold Site.reads Parity.bit
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> exact id
  · intro u
    fin_cases u <;> rfl
  · intro i; fin_cases i <;> rfl

private lemma triple (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r, s) → (if r = 1 then turn s else s) = i)
    (X : (rack h D J).tri.Earn V p a) : Earn V h D (insert j J) i a := by
  refine place trit id hj ?_ ?_ (by decide) H X
  · rw [e]
    exact fun _ _ _ => id
  · simp [trit, Site.mass, u]

lemma oddBit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = false) :
    Earn V h D (insert j J) 1 (S V ((D j).weight * b) (a + (D j).weight)) := by
  have x := Board.Earn.insertBit B A (by decide) one_pos (D j).pos
  rw [mul_one] at x
  exact binary hj e (by decide) x

lemma evenBit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = false) :
    Earn V h D (insert j J) 2 (S V ((D j).weight * a) b) :=
  binary hj e (by decide) (Board.Earn.ordered A B (D j).pos)

lemma oddTrit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1) :
    Earn V h D (insert j J) 1 (S V (2 * b) (a + 2)) := by
  have x := Board.Earn.insertTrit B A (by decide) one_pos
  rw [mul_one] at x
  exact triple hj e u (by decide) x

lemma evenTrit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1) :
    Earn V h D (insert j J) 2 (K V a a b) :=
  triple hj e u (by decide) (Board.Earn.ternary A B)

end Shannon.Axial.Wave.Masks
