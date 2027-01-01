module

public import F5AP.Openings

/-!
# Exclusions on the three leading triples

Remember just whether either of the two positions after the pivot
has a first mark. For an early mark in the other row, a double mark
with its original H can be excluded here. A replacement by R will
require a separate test using 96 or the later mark.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined
open Tensor Seed

namespace Heads

def plain := panel A R R
def single := panel joint R R

def ordinary := pts R ∪ pts H
def hit := ((anyLetter ×ˢ pts M) ×ˢ anyLetter) ∪ ((anyLetter ×ˢ ordinary) ×ˢ pts M)
def rest := (anyLetter ×ˢ ordinary) ×ˢ ordinary
def all := hit ∪ rest

def original := ((anyLetter ×ˢ pts M) ×ˢ anyLetter) ∪
  ((anyLetter ×ˢ pts H) ×ˢ (pts M ∪ pts H))
def changed := (pts [96] ×ˢ anyLetter) ×ˢ anyLetter
def atD := (pts D.flatten ×ˢ anyLetter) ×ˢ anyLetter

variable {P Q J : Set Tri}

lemma early (u : Apart P (pts M) (pts M ∪ ordinary))
    (v : Apart Q (pts M) (pts M ∪ ordinary)) :
    Apart ((J ×ˢ P) ×ˢ Q) hit all :=
  ((u.l.snd.fst.mix u.r.snd.fst).mix u.r.snd.fst).left
    ((u.r.flip.snd.fst.mix v.l.snd).mix v.r.snd)

lemma start : Apart a2 hit all := early Separated.um Separated.um

lemma keep : Apart (pivotKeep ∪ markKeep) hit all :=
  (early Separated.cm Separated.cm).union
    ((early Separated.nm Separated.cm).union (early Separated.um Separated.nm))

lemma normal : Apart markAny original all := by
  have m := Separated.nm
  have n := Separated.nh
  have v := Separated.um
  exact (((m.l.snd.fst.mix m.r.snd.fst).mix m.r.snd.fst).left
      ((m.r.r.flip.snd.fst.mix n.snd.fst).mix n.snd.fst)).union
    (((v.l.snd.fst.mix v.r.snd.fst).mix v.r.snd.fst).left
      ((v.r.r.flip.snd.fst.mix (m.l.left m.r.r.flip).snd).mix (m.r.left n).snd))

lemma pivot : Apart pivotAny atD plain :=
  (checked (by decide +kernel)).fst.fst

lemma replace : Apart markAny changed (changed ∪ plain) := by
  have e : Apart (pts C) (pts [96]) (pts [96] ∪ pts A) := by
    rw [← pts_append]; exact checked (by decide +kernel)
  exact (e.l.fst.fst.mix e.r.fst.fst).union (e.l.fst.fst.mix e.r.fst.fst)

lemma unmarked : Apart a2 plain plain := (checked (by decide +kernel)).fst.fst

lemma keep_sub : pivotKeep ∪ markKeep ⊆ pivotAny ∪ markAny :=
  Set.union_subset_union
    (Set.prod_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) (Set.subset_univ _))
    (Set.union_subset_union (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) Set.Subset.rfl)

lemma later {l i j} (hi : pts i ⊆ ordinary) (hj : pts j ⊆ ordinary) :
    panel l i j ⊆ rest := Set.prod_mono (Set.prod_mono (Set.subset_univ _) hi) hj

lemma first {l i} (hi : pts i ⊆ ordinary) : panel l i M ⊆ hit :=
  (Set.prod_mono (Set.prod_mono (Set.subset_univ _) hi) Set.Subset.rfl).trans Set.subset_union_right

lemma left (l) : atOne l ⊆ (anyLetter ×ˢ pts M) ×ˢ anyLetter :=
  Set.prod_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl) Set.Subset.rfl

lemma hitS : firstS ⊆ hit :=
  Set.union_subset ((left _).trans Set.subset_union_left) (first Set.subset_union_left)
lemma hitD : firstD ⊆ hit :=
  Set.union_subset ((left _).trans Set.subset_union_left) (first Set.subset_union_right)
lemma hit96 : first96 ⊆ hit := first Set.subset_union_left

lemma origD : firstD ⊆ original :=
  Set.union_subset_union (left _)
    (Set.prod_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl) Set.subset_union_left)
lemma origWhole : whole ⊆ original :=
  (Set.prod_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
    Set.subset_union_right).trans Set.subset_union_right

lemma changed_sub : changed ⊆ atD :=
  Set.prod_mono (Set.prod_mono (pts_sub (by decide +kernel)) Set.Subset.rfl) Set.Subset.rfl
lemma changed96 : first96 ⊆ changed :=
  Set.prod_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) (Set.subset_univ _)
lemma changedEx : exceptional ⊆ changed :=
  Set.prod_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) (Set.subset_univ _)

end Heads
end Shannon.Five.Refined

/-!
## Covers of the first row

Separate the terms according to which old suffix they use. The
other row may inspect the first two positions, the pivot, or the
late second mark. Each inspection needs only a small cover.
-/

namespace Shannon.Five.Refined
open Tensor

namespace Outer
open Heads

variable {α β : Type} (x : Shape α) (t : Path α)

def regular := (firstD ×ˢ t.second) ∪ (whole ×ˢ x.double.both)
def late := (first96 ×ˢ t.far) ∪ (exceptional ×ˢ x.double.high)
def doubles := regular x t ∪ late x t
def singles := (firstS ×ˢ t.ordinary) ∪ (single ×ˢ x.single)
def zero := plain ×ˢ x.plain
def marks := doubles x t ∪ singles x t
def row (X Y : Set β) := (doubles x t ×ˢ Y) ∪ ((singles x t ∪ zero x) ×ˢ X)

lemma cover (X Y : Set β) :
    shuffle ⁻¹' (earlier t X Y ∪ Refined.later x X Y) = row x t X Y := by
  simp only [earlier,Refined.later,term,Set.preimage_union,unshuffle,
    row,doubles,singles,regular,late,zero,plain,single,Set.union_prod]
  grind

lemma atStart : doubles x t ⊆ (hit ×ˢ Set.univ) ∪ (rest ×ˢ x.double.both) :=
  Set.union_subset
    (Set.union_subset_union (Set.prod_mono hitD (Set.subset_univ _))
      (Set.prod_mono (Heads.later Set.subset_union_right Set.subset_union_right) Set.Subset.rfl))
    (Set.union_subset_union (Set.prod_mono hit96 (Set.subset_univ _))
      (Set.prod_mono (Heads.later Set.subset_union_left Set.subset_union_left)
        Set.subset_union_right))

lemma atMarks : marks x t ⊆ (hit ×ˢ Set.univ) ∪ (rest ×ˢ x.marked) :=
  Set.union_subset
    ((atStart x t).trans (Set.union_subset_union Set.Subset.rfl
      (Set.prod_mono Set.Subset.rfl Set.subset_union_right)))
    (Set.union_subset_union (Set.prod_mono hitS (Set.subset_univ _))
      (Set.prod_mono (Heads.later Set.subset_union_left Set.subset_union_left) Set.subset_union_left))

lemma atAll : (marks x t ∪ zero x) ⊆ Heads.all ×ˢ Set.univ := by
  rw [Heads.all,Set.union_prod]
  exact Set.union_subset
    ((atMarks x t).trans (Set.union_subset_union Set.Subset.rfl
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))))
    ((Set.prod_mono (Heads.later Set.subset_union_left Set.subset_union_left)
      (Set.subset_univ _)).trans Set.subset_union_right)

lemma atPivot : doubles x t ⊆ atD ×ˢ Set.univ := by
  have u : ∀ i j, panel D.flatten i j ⊆ atD := fun _ _ =>
    Set.prod_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) (Set.subset_univ _)
  have a : firstD ⊆ atD := Set.union_subset
    (Set.prod_mono (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) Set.Subset.rfl) (u _ _)
  exact Set.union_subset
    (Set.union_subset (Set.prod_mono a (Set.subset_univ _)) (Set.prod_mono (u _ _) (Set.subset_univ _)))
    (Set.union_subset (Set.prod_mono (changed96.trans changed_sub) (Set.subset_univ _))
      (Set.prod_mono (changedEx.trans changed_sub) (Set.subset_univ _)))

lemma original_sub : regular x t ⊆ original ×ˢ Set.univ :=
  Set.union_subset (Set.prod_mono origD (Set.subset_univ _))
    (Set.prod_mono origWhole (Set.subset_univ _))

lemma late_sub : late x t ⊆ changed ×ˢ (t.far ∪ x.double.high) :=
  Set.union_subset (Set.prod_mono changed96 Set.subset_union_left)
    (Set.prod_mono changedEx Set.subset_union_right)

lemma singles_sub : singles x t ⊆ Set.univ ×ˢ (x.single ∪ t.ordinary) :=
  Set.union_subset (Set.prod_mono (Set.subset_univ _) Set.subset_union_right)
    (Set.prod_mono (Set.subset_univ _) Set.subset_union_left)

lemma atEnd (s : t.far ⊆ t.second) :
    doubles x t ⊆ Set.univ ×ˢ (t.second ∪ x.double.both) :=
  Set.union_subset
    (Set.union_subset (Set.prod_mono (Set.subset_univ _) Set.subset_union_left)
      (Set.prod_mono (Set.subset_univ _) Set.subset_union_right))
    (Set.union_subset (Set.prod_mono (Set.subset_univ _) (s.trans Set.subset_union_left))
      (Set.prod_mono (Set.subset_univ _) (Set.Subset.trans Set.subset_union_right
        Set.subset_union_right)))

end Outer
end Shannon.Five.Refined

/-!
## Comparing the two output rows

For a marked midpoint one endpoint must be doubly marked by
the old suffix condition. For a midpoint with no mark use V
at both initial positions, and the pivot test if neither endpoint
is marked. These are the only comparisons needed across rows.
-/

namespace Shannon.Five.Refined.Outer
open Tensor Seed Heads

variable {α β : Type} [AddCommMonoid α] [AddCommMonoid β]
  {x : Shape α} {t : Path α} {J : Set Head} {U S T : Set α}

lemma front (a : Apart J hit Heads.all) (b : Apart U S T) :
    Apart (J ×ˢ U) ((hit ×ˢ Set.univ) ∪ (rest ×ˢ S)) ((hit ×ˢ Set.univ) ∪ (rest ×ˢ T)) :=
  (a.l.fst.mix a.r.fst).left (a.r.flip.fst.mix b.snd)

lemma none (a : Apart J hit Heads.all) (b : Apart U S x.plain) :
    Apart (J ×ˢ U) ((hit ×ˢ Set.univ) ∪ (rest ×ˢ S)) (zero x) :=
  (a.r.fst.left b.snd).mono Set.Subset.rfl Set.Subset.rfl
    (Set.prod_mono (Heads.later Set.subset_union_left Set.subset_union_left) Set.Subset.rfl)

lemma passive (h : Separated x t) :
    Apart (pivotAny ×ˢ t.passive) (doubles x t) (marks x t ∪ zero x) := by
  have d := atEnd x t h.sub
  have dd : Apart t.passive (t.second ∪ x.double.both) (t.second ∪ x.double.both) :=
    h.ld.r.r.split h.ld.l.r h.lc.l.r
  have ds := (h.ld.l.l.mix h.ld.r.l).left (h.lc.l.l.mix h.lc.r)
  exact ((dd.snd.mono Set.Subset.rfl d d).mix
    (ds.snd.mono Set.Subset.rfl d (singles_sub x t))).mix
    (pivot.fst.mono Set.Subset.rfl (atPivot x t) Set.Subset.rfl)

lemma againstPlain (J : Set α) :
    Apart ((pivotKeep ∪ markKeep) ×ˢ J) (doubles x t) (zero x) := by
  have a : Apart (pivotAny ×ˢ J) (doubles x t) (zero x) :=
    pivot.fst.mono Set.Subset.rfl (atPivot x t) Set.Subset.rfl
  have b : Apart (markAny ×ˢ J) (doubles x t) (zero x) :=
    (normal.fst.mono Set.Subset.rfl (original_sub x t)
      (Set.Subset.trans Set.subset_union_right (atAll x t))).left
      (Heads.replace.r.fst.mono Set.Subset.rfl (late_sub x t) Set.Subset.rfl)
  rw [Set.union_prod]
  exact (a.union b).mono (by rw [← Set.union_prod,← Set.union_prod]
                             exact Set.prod_mono keep_sub Set.Subset.rfl) Set.Subset.rfl Set.Subset.rfl

lemma active (h : Separated x t) :
    Apart ((pivotKeep ∪ markKeep) ×ˢ t.soft) (doubles x t) (marks x t ∪ zero x) :=
  ((front Heads.keep h.soft).mono Set.Subset.rfl (atStart x t) (atMarks x t)).mix
    (againstPlain _)

lemma relaxed (h : Separated x t) :
    Apart (markAny ×ˢ t.relaxed) (doubles x t) (marks x t ∪ zero x) := by
  have a := normal.fst.mono (Set.Subset.refl (markAny ×ˢ t.relaxed))
    (original_sub x t) (atAll x t)
  have f := late_sub x t
  exact a.left (((a.l.l.r.flip.mix
    (Heads.replace.l.fst.mono Set.Subset.rfl f f)).mix
    ((h.lf.left h.lt).snd.mono Set.Subset.rfl f (singles_sub x t))).mix
    (Heads.replace.r.fst.mono Set.Subset.rfl f Set.Subset.rfl))

lemma newMark (h : Separated x t) :
    Apart (a2 ×ˢ t.mark) (doubles x t) (marks x t ∪ zero x) :=
  ((front start h.qc.r).mono Set.Subset.rfl (atStart x t) (atMarks x t)).mix
    ((none start h.qc.l).mono Set.Subset.rfl (atStart x t) Set.Subset.rfl)

def other (t : Path α) :=
  (pivotAny ×ˢ t.passive) ∪ (((pivotKeep ∪ markKeep) ×ˢ t.soft) ∪
    ((markAny ×ˢ t.relaxed) ∪ (a2 ×ˢ t.mark)))

lemma across (h : Separated x t) {X Y : Set β} (q : Apart Y X X)
    {B : Set (Head × α)} (s : B ⊆ other t) :
    Apart ((B ×ˢ Y) ∪ ((a2 ×ˢ t.ordinary) ×ˢ X)) (row x t X Y) (row x t X Y) := by
  have m := ((passive h).union ((active h).union ((relaxed h).union (newMark h)))).mono
    s Set.Subset.rfl Set.Subset.rfl
  have d := (front start h.vv.r).mono Set.Subset.rfl (atMarks x t) (atMarks x t)
  have z := (none start h.vv.l).mono Set.Subset.rfl (atMarks x t) Set.Subset.rfl
  have r := d.flip.l.flip
  exact (m.l.l.fst.split (m.l.r.mix m.r).fst q.snd).union
    (r.l.fst.split (r.r.mix z.flip.l.flip).fst
      (d.r.flip.r.split z.flip.r.flip Heads.unmarked.fst).fst)

end Shannon.Five.Refined.Outer

/-!
## The two refined matrices

The first row uses the price of the eight-point alphabet explicitly
in the single-mark term. The second row counts the new markers and
the unmarked part of the ordinary list.
-/

namespace Shannon.Five.Refined
open Tensor Seed

def Bill.mat (k p u g d e q : ℕ) (z : Bill) : Mat :=
  ⟨z.left k p g,z.pairs k p (priceH k p u),36*k*(36*k)*(36*k)*z.row.ordinary,q,d*d*d*e⟩

def F11 (k p u g d : ℕ) :=
  (Bill.eleven k p u).mat k p u g d (d*(d*(d*width d 4))) (q11 k p)

def F12 (k p u g d : ℕ) :=
  (Bill.twelve k p u).mat k p u g d (d*(d*(d*width d 5))) (q12 k p)

variable {T : Graph} {v : Global T} {d e k p u g q : ℕ} (K : Lines v d k p)
  {S : Room v e} {t : Path S.α} {z : Bill}

lemma combine (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters))
    (h : Built S t z)
    (hs : ∃ M ⊆ Outer.other t, Order ((room2 K).prod S) M (a2 ×ˢ t.ordinary) q) :
    Mat.Valid v (z.mat k p u g d e q) := by
  obtain ⟨⟨x,hx⟩,hw⟩ := h
  obtain ⟨M,hm,o⟩ := hs
  intro a b f P
  have m := (first K P he hg hw hx).shuffle
  rw [Outer.cover] at m
  obtain ⟨X,sub,px⟩ := m
  refine ⟨((room2 K).prod S).prod P.room,X,(M ×ˢ P.Y) ∪ ((a2 ×ˢ t.ordinary) ×ˢ P.X),px,?_,?_⟩
  · exact o.markers ((cut2 K).total.prod hx.save.cut.total) P
  · exact (Outer.across hx.sep P.sep hm).mono Set.Subset.rfl sub sub

lemma eleven_valid (hp : 3*k ≤ p) (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters)) :
    Mat.Valid v (F11 k p u g d) :=
  combine K he hg (built11 K he) (second K (second11 K hp))

lemma twelve_valid (hp : 3*k ≤ p) (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters)) :
    Mat.Valid v (F12 k p u g d) :=
  combine K he hg (built12 K he) (second K (second12 K hp))

end Shannon.Five.Refined
