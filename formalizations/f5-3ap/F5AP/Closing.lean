module

public import F5AP.FirstRow

/-!
# Exclusions on a suffix

The first row is described by a shape and the second by a path.
We also compare the path of second marks with the shape, as needed
to insert the next group of double marks. The last two exclusions
are for the exceptional singleton at the pivot.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined
open Tensor

def savedV : List ℕ := [40,73,42,14,120,93]
def savedEnd : List ℕ := [40,44,116,118,42,117]

variable {α : Type} [AddCommMonoid α] {x : Shape α} {t : Path α}

structure Separated (x : Shape α) (t : Path α) : Prop where
  sub : t.far ⊆ t.second
  vv : Apart t.ordinary x.marked x.any
  qc : Apart t.mark x.double.both x.any
  dc : Apart t.second x.double.both x.any
  lc : Apart t.passive x.double.both (x.marked ∪ t.ordinary)
  ld : Apart t.passive t.second (x.marked ∪ (t.ordinary ∪ t.second))
  lg : Apart t.passive t.after x.marked
  soft : Apart t.soft x.double.both x.marked
  lt : Apart t.relaxed x.double.high (x.single ∪ t.ordinary)
  lf : Apart t.relaxed t.far (x.single ∪ t.ordinary)

def Shape.more (x : Shape α) (t : Path α) :=
  x.extend t (pts R) (pts M) (pts H) (pts M) (pts savedV)

namespace Separated

lemma um : Apart (pts V) (pts M) (pts M ∪ (pts R ∪ pts H)) := by
  rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
lemma nm : Apart (pts N) (pts M) (pts M ∪ (pts R ∪ pts H)) := by
  rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
lemma nh : Apart (pts N) (pts H) (pts R ∪ pts H) := by
  rw [← pts_append]; exact checked (by decide +kernel)
lemma cm : Apart (pts carry) (pts M) (pts M ∪ (pts R ∪ pts H)) := by
  rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
lemma lm : Apart (pts L) (pts M) (pts N ∪ pts (Z ++ returns)) := by
  rw [← pts_append]; exact checked (by decide +kernel)
lemma ln : Apart (pts L) (pts N) (pts N ∪ pts V) := by
  rw [← pts_append]; exact checked (by decide +kernel)

variable (s : Separated x t)
include s

lemma both : (x.more t).double.both = (pts M ×ˢ t.second) ∪ (pts H ×ˢ x.double.both) := by
  simp only [Shape.more,Shape.extend,Parts.both]
  rw [Set.union_union_union_comm,← Set.prod_union,← Set.prod_union,Set.union_eq_self_of_subset_right s.sub]

lemma cross {K Y : Set α} (hd : Apart Y x.double.both x.any) :
    Apart ((pts N ×ˢ K) ∪ (pts V ×ˢ Y)) (x.more t).double.both (x.more t).any := by
  rw [Shape.any,Shape.marked,s.both]
  exact ((nm.r.l.fst.mix ((nm.l.fst.mix nm.r.l.fst).mix (nm.l.fst.mix nm.r.r.fst))).left
    (nh.l.fst.mix ((nm.r.r.flip.fst.mix nh.l.fst).mix (nm.r.r.flip.fst.mix nh.r.fst)))).union
    ((um.r.l.fst.mix ((um.l.fst.mix um.r.l.fst).mix (um.l.fst.mix um.r.r.fst))).left
      (hd.l.snd.mix ((um.r.r.flip.fst.mix hd.r.l.snd).mix (um.r.r.flip.fst.mix hd.r.r.snd))))

lemma ordinary : Apart (pts V ×ˢ t.ordinary) (x.more t).marked (x.more t).any := by
  rw [Shape.any,Shape.marked,s.both]
  have b := s.vv.flip.l.flip
  have c := s.vv.flip.r.flip
  exact ((um.r.l.fst.mix ((um.l.fst.mix um.r.l.fst).mix (um.l.fst.mix um.r.r.fst))).left
    (b.l.snd.mix ((um.r.l.flip.fst.mix b.r.l.snd).mix (um.r.l.flip.fst.mix b.r.r.snd)))).left
    ((um.r.l.fst.mix ((um.l.fst.mix um.r.l.fst).mix (um.l.fst.mix um.r.r.fst))).left
      (c.l.snd.mix ((um.r.r.flip.fst.mix c.r.l.snd).mix (um.r.r.flip.fst.mix c.r.r.snd))))

lemma passive : Apart (pts L ×ˢ t.passive) (x.more t).double.both
    ((x.more t).marked ∪ (pts V ×ˢ t.ordinary)) := by
  rw [Shape.marked,s.both]
  exact (((s.ld.r.l.snd.mix s.ld.l.l.snd).mix (s.ld.r.r.snd.mix s.ld.l.r.snd)).mix
    s.ld.r.l.snd).left (((s.lc.r.snd.mix s.lc.l.l.snd).mix
      (s.ld.l.r.flip.snd.mix s.lc.l.r.snd)).mix s.lc.r.snd)

lemma second (i : Bool) : Apart (pts L ×ˢ t.passive) (t.add i).second
    ((x.more t).marked ∪ ((t.add i).ordinary ∪ (t.add i).second)) := by
  rw [Shape.marked,s.both]
  exact (((lm.l.flip.fst.mix s.lg.l.snd).mix
    (lm.l.flip.fst.mix s.lg.r.snd)).mix
    (ln.r.fst.mix (ln.l.fst.mix ln.r.fst))).left
    (((s.ld.r.l.snd.mix s.ld.l.l.snd).mix (s.ld.r.r.snd.mix s.ld.l.r.snd)).mix
      (s.ld.r.l.snd.mix (ln.r.flip.fst.mix s.ld.r.r.snd)))

lemma older : Apart ((anyLetter ×ˢ t.passive) ∪ (pts carry ×ˢ t.soft))
    (x.more t).double.both (x.more t).marked := by
  rw [Shape.marked,s.both]
  exact (((s.ld.r.l.snd.mix s.ld.l.l.snd).mix (s.ld.r.r.snd.mix s.ld.l.r.snd)).left
    ((s.lc.r.snd.mix s.lc.l.l.snd).mix (s.ld.l.r.flip.snd.mix s.lc.l.r.snd))).union
    (((cm.l.fst.mix cm.r.l.fst).mix (cm.l.fst.mix cm.r.r.fst)).left
      ((cm.r.r.flip.fst.mix s.soft.l.snd).mix (cm.r.r.flip.fst.mix s.soft.r.snd)))

lemma extend (i : Bool) : Separated (x.more t) (t.add i) := by
  refine ⟨?_,s.ordinary,s.cross s.qc,s.cross s.dc,s.passive,s.second i,?_,s.older,?_,?_⟩
  · cases i
    · exact (Set.prod_mono Set.Subset.rfl s.sub).trans Set.subset_union_right
    · exact Set.Subset.rfl
  · rw [Shape.marked,s.both]
    exact (lm.r.flip.fst.mix s.lg.l.snd).mix (lm.r.flip.fst.mix s.lg.r.snd)
  · cases i
    · exact ((s.lf.r.snd.mix s.lf.l.snd).mix s.lf.r.snd).left
        ((s.lt.r.snd.mix s.lt.l.snd).mix s.lt.r.snd)
    · exact s.passive.mono Set.Subset.rfl Set.subset_union_right
        (Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
  · cases i
    · exact (s.lf.r.snd.mix s.lf.l.snd).mix s.lf.r.snd
    · exact (s.second true).l.l.mix (s.second true).r.l

end Separated
end Shannon.Five.Refined

/-!
## The single marks reserved for the closing term

At the new position, save Q followed by the old carry set.
The old saved words receive an ordinary letter U at the front.
The exclusions with a carry on just one side are needed to repeat
the construction.
-/

namespace Shannon.Five.Refined
open Tensor

variable {T : Graph} {v : Global T} {d e k p u q : ℕ} {S : Room v e}
  {x : Shape S.α} {t : Path S.α} {z : Size}

structure Savings (S : Room v e) (x : Shape S.α) (t : Path S.α) (z : Size) : Prop where
  plain : S.Pays x.plain z.plain
  saved : S.Pays x.saved z.saved
  cut : Final S t.ordinary x.carry z.ordinary z.carry
  sub : x.saved ⊆ x.single
  ssa : Apart x.saved x.saved x.plain
  ass : Apart x.plain x.saved x.saved
  ska : Apart x.saved x.carry x.plain
  aks : Apart x.plain x.carry x.saved

lemma Savings.extend (a : Savings S x t z) (vv : Apart t.ordinary x.marked x.any)
    {P : Room v d} {U B H Q K V : Set P.α} {w : Count} {m h : ℕ}
    {r : Path (P.prod S).α} (hr : r.ordinary = V ×ˢ t.ordinary)
    (hu : P.Pays U u) (hq : P.Pays Q q) (hv : Final P V K (36*k) (6*k))
    (qb : Q ⊆ B) (qq : Apart Q Q U) (uq : Apart U Q Q)
    (qk : Apart Q K U) (uk : Apart U Q K) :
    Savings (P.prod S) (x.extend t U B H Q K) r (z.extend u m (36*k) h q (6*k) w) := by
  have f := vv.mono a.cut.sub (a.sub.trans Set.subset_union_left) Set.Subset.rfl
  have kss := f.r.l.mono Set.Subset.rfl Set.Subset.rfl a.sub
  refine ⟨hu.prod a.plain,(hq.prod a.cut.last).add (hu.prod a.saved) qq.fst kss.snd,?_,
    Set.union_subset_union (Set.prod_mono qb a.cut.sub) (Set.prod_mono Set.Subset.rfl a.sub),
    (qq.fst.left f.l.snd).union (a.ska.snd.left a.ssa.snd),
    uq.fst.split a.aks.snd a.ass.snd, qk.fst.union a.ska.snd,
    uk.flip.fst.mix a.aks.snd⟩
  rw [hr]
  exact hv.prod a.cut

variable (K : Lines v d k p)

lemma ordinaryCut : Final K.room (pts V) (pts savedV) (36*k) (6*k) :=
  Final.list K.toScale V
    [74,55,89,10,113,61,49,104,21,68,48,31,12,71,97,58,81,85,114,3,116,117,
     123,62,90,44,7,66,86,118] savedV 36 (by decide +kernel)

lemma lastCut : Final K.room (pts V) (pts savedEnd) (36*k) (6*k) :=
  Final.list K.toScale V
    [74,55,89,10,113,61,49,104,21,68,48,93,31,123,12,71,97,58,81,90,66,85,114,
     120,3,7,62,73,86,14] savedEnd 36 (by decide +kernel)

structure Interval (S : Room v e) (x : Shape S.α) (t : Path S.α) (z : Size) : Prop where
  row : FirstRow S x z
  save : Savings S x t z
  sep : Separated x t

def Size.more (k p u : ℕ) (w : Count) (z : Size) :=
  z.extend (36*k) (2*k) (36*k) (priceH k p u) (2*k) (6*k) w

lemma Interval.extend {w : Count} (he : Eleven K u) (i : Bool)
    (a : Interval S x t z) (hw : Ways S t w) :
    Interval (K.room.prod S) (x.more t) (t.add i) (z.more k p u w) := by
  have r : K.room.Pays (pts R) (36*k) := K.toScale.plain _ (by decide +kernel)
  have m : K.room.Pays (pts M) (2*k) := K.toScale.plain _ (by decide)
  have mm : Apart (pts M) (pts M) (pts R ∪ (pts H ∪ pts savedV)) := by
    rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
  have mk : Apart (pts M) (pts savedV) (pts R ∪ pts H) := by
    rw [← pts_append]; exact checked (by decide +kernel)
  have uq : Apart (pts R) (pts M) (pts M) := checked (by decide +kernel)
  have uk : Apart (pts R) (pts M) (pts savedV) := checked (by decide +kernel)
  exact ⟨a.row.extend r (he.payH K) (.all m) a.save.cut a.sep.vv a.sep.dc mm mk uq uk hw k,
    a.save.extend a.sep.vv rfl r m (ordinaryCut K) Set.Subset.rfl mm.l uq mk.l uk,a.sep.extend i⟩

end Shannon.Five.Refined

/-!
## Initializing the first row

In either of the last two positions 41 is used immediately and 92
is eligible to be saved. Only the double mark with the two final
positions marked is available within this interval.
-/

namespace Shannon.Five.Refined
open Tensor

def finalShape : Shape Tri := ⟨pts endR,pts endM,pts [92],pts savedEnd,⟨∅,∅⟩⟩
def finalPath : Path Tri :=
  ⟨⟨pts V,pts endL,Set.univ,pts endN⟩,∅,∅,pts endN,pts endN,pts endL⟩
def finalSize (k : ℕ) : Size := ⟨36*k,k,k,6*k,36*k,⟨0,0⟩⟩

def twoShape := finalShape.extend finalPath (pts endR) (pts endM) (pts endR) (pts [92]) (pts savedEnd)
def twoSize (k : ℕ) := (finalSize k).extend (36*k) (2*k) (36*k) (36*k) k (6*k) (.one true (2*k))

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

lemma finalOrdinary : Apart finalPath.ordinary finalShape.marked finalShape.any := by
  simp only [Shape.marked,Shape.any,Parts.both,finalPath,finalShape,Set.union_empty,← pts_append]
  exact checked (by decide +kernel)

lemma finalSavings : Savings K.room finalShape finalPath (finalSize k) := by
  have h := K.toScale.plain [92] (by decide)
  rw [show [92].length = 1 by rfl, one_mul] at h
  refine ⟨K.toScale.plain endR (by decide +kernel),h,lastCut K,pts_sub (by decide +kernel),
    checked (by decide +kernel),checked (by decide +kernel),
    checked (by decide +kernel),checked (by decide +kernel)⟩

lemma finalRow : FirstRow K.room finalShape (finalSize k) := by
  intro f a b c i P y hy h
  have first := K.toScale.plain [41] (by decide)
  rw [show [41].length = 1 by rfl,one_mul] at first
  have g : Apart (pts [41]) (pts [41] ∪ pts [92])
      (pts [92] ∪ (pts endR ∪ pts savedEnd)) := by
    rw [← pts_append,← pts_append,← pts_append]; exact checked (by decide +kernel)
  have w := g.flip.l.flip
  have q := g.flip.r.flip
  have rk : Apart (pts [41]) (pts endR) (pts savedEnd) := checked (by decide +kernel)
  have step := (first.prod hy.one).has.add h
    ((w.l.fst.mix w.r.l.fst).mix w.r.r.fst)
    ((q.l.fst.split q.r.l.fst hy.finish.snd).split (q.r.r.fst.left rk.fst) hy.old.snd)
  simp only [finalSize,Count.bill,zero_mul,zero_add]
  apply step.mono
  have z : pts endM = pts [41] ∪ pts [92] := pts_append [41] [92]
  simp only [Shape.closing,Shape.total,finalShape,Parts.attach,Set.empty_prod,
    Set.empty_union,z,Set.union_prod,Ending.singles,Set.prod_union]
  grind

lemma finalWays : Ways K.room finalPath (.one true (2*k)) := by
  refine ⟨.one true (pts endN),⟨?_,Set.Subset.rfl⟩,
    .one _ (.one (K.toScale.plain endN (by decide)) (checked (by decide +kernel)))⟩
  rw [Parts.one_both]
  exact Set.Subset.rfl

lemma markCut : Final K.room (pts endM) (pts [92]) (2*k) k := by
  simpa only [List.length_singleton,one_mul] using
    Final.list K.toScale endM [41] [92] 2 (by decide +kernel)

lemma twoSavings : Savings (K.room.prod K.room) twoShape terminal (twoSize k) :=
  (finalSavings K).extend finalOrdinary rfl (finalSavings K).plain (markCut K).last
    (lastCut K) (markCut K).sub (checked (by decide +kernel)) (checked (by decide +kernel))
    (checked (by decide +kernel)) (checked (by decide +kernel))

lemma twoRow : FirstRow (K.room.prod K.room) twoShape (twoSize k) := by
  have e : K.room.Pays (pts endR) (36*k) := (finalSavings K).plain
  refine (finalRow K).extend e e (markCut K) (lastCut K) finalOrdinary ?_ ?_ ?_
    (checked (by decide +kernel)) (checked (by decide +kernel)) (finalWays K) k
  · simp only [finalShape,Parts.both,Set.union_empty]
    exact Apart.void.flip
  · rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
  · rw [← pts_append]; exact checked (by decide +kernel)

end Shannon.Five.Refined

/-!
## The terminal exclusions

Here the cover for a first mark followed by a second uses M × N.
The larger cover for the second mark alone uses the interlaced
sequence of 138 pairs.
-/

namespace Shannon.Five.Refined
open Tensor Ends

lemma twoSeparated : Separated twoShape terminal := by
  have nm : Apart (pts endN) (pts endM) (pts endR ∪ pts endM) := by
    rw [← pts_append]; exact checked (by decide +kernel)
  have vm : Apart (pts V) (pts endM) (pts endR ∪ pts endM) := by
    rw [← pts_append]; exact checked (by decide +kernel)
  have cm : Apart (pts [85,109]) (pts endM) (pts endR ∪ pts endM) := by
    rw [← pts_append]; exact checked (by decide +kernel)
  have ln : Apart (pts endL) (pts endN) (pts V ∪ (pts endM ∪ pts endN)) := by
    rw [← pts_append,← pts_append]; exact checked (by decide +kernel)
  constructor
  · exact Set.Subset.rfl
  all_goals
    simp only [Shape.any,Shape.marked,twoShape,Shape.extend,finalShape,Parts.both,terminal,
      finalPath,finishRoute,Set.prod_empty,Set.union_empty,Set.union_self]
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · exact (nm.l.fst.mix ((nm.r.fst.mix nm.l.fst).mix nm.r.fst)).union
      (vm.l.fst.mix ((vm.r.fst.mix vm.l.fst).mix vm.r.fst))
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · exact ((ln.l.snd.mix ln.r.l.snd).mix ln.r.r.snd).union
      ((cm.r.fst.mix cm.l.fst).mix cm.r.fst)
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)
  · simp only [← Rect.single,← Rect.append]
    exact Rect.apart (by decide +kernel)

variable {T : Graph} {v : Global T} {d k p : ℕ}

lemma intervalEnd (K : Lines v d k p) :
    Interval (K.room.prod K.room) twoShape terminal (twoSize k) :=
  ⟨twoRow K,twoSavings K,twoSeparated⟩

end Shannon.Five.Refined

/-!
## Intervals of the two lengths

The rightmost ordinary positions are common to both constructions.
After reaching position six, add positions five, four, three with
the early flag, retaining the conditional price for a late second mark.
-/

namespace Shannon.Five.Refined
open Tensor

structure Bill where
  row : Size
  ways : Count

namespace Bill

def add (k p u : ℕ) (w : Count) (b : Bill) : Bill :=
  ⟨b.row.more k p u b.ways,w⟩

def last (k p u : ℕ) : Bill := ⟨twoSize k,(Totals.init k p u).terms⟩

def four (k p u : ℕ) : Bill :=
  let a := Totals.init k p u
  let b := (((last k p u).add k p u (short1 k p u)).add k p u (short2 k p u)).add
    k p u (a.close k p true true true .few .few)
  b.add k p u ((a.extend k p u).close k p true true true .few .few)

def five (k p u : ℕ) : Bill :=
  let a := ((Totals.init k p u).extend k p u).extend k p u
  (four k p u).add k p u (a.close k p true true true .normal .more)

def eleven (k p u : ℕ) : Bill :=
  let a := ((Totals.init k p u).extend k p u).extend k p u
  let b := (four k p u).add k p u (a.close k p false true true .normal .more)
  let c := b.add k p u ((a.extend k p u).close k p false false true .normal .normal)
  c.add k p u (((a.extend k p u).extend k p u).close k p false false false .normal .normal)

def twelve (k p u : ℕ) : Bill :=
  let a := (((Totals.init k p u).extend k p u).extend k p u).extend k p u
  let b := (five k p u).add k p u (a.close k p false true true .normal .normal)
  let c := b.add k p u ((a.extend k p u).close k p false false true .normal .normal)
  c.add k p u (((a.extend k p u).extend k p u).close k p false false false .normal .normal)

end Bill

variable {T : Graph} {v : Global T} {d e k p u : ℕ} (K : Lines v d k p)
  {S : Room v e} {t : Path S.α} {b : Bill}

def Built (S : Room v e) (t : Path S.α) (b : Bill) : Prop :=
  (∃ x, Interval S x t b.row) ∧ Ways S t b.ways

def earlyPath (t : Path S.α) := ((t.add false).add false).add false

def latePath : (n : ℕ) → Path (tail K n).α
  | 0 => terminal
  | n+1 => (latePath n).add true

variable (h : Eleven K u)
include h

lemma Built.step {w : Count} (a : Built S t b) (i : Bool)
    (hw : Ways (K.room.prod S) (t.add i) w) :
    Built (K.room.prod S) (t.add i) (b.add k p u w) := by
  obtain ⟨⟨x,hx⟩,p⟩ := a
  exact ⟨⟨_,hx.extend K h i p⟩,hw⟩

lemma built4 : Built (tail K 4) (latePath K 4) (.four k p u) := by
  let a := regularEnd K h
  have b : Built (K.room.prod K.room) terminal (.last k p u) :=
    ⟨⟨_,intervalEnd K⟩,a.state.ways⟩
  have c := (b.step K h true (ways1 K h)).step K h true (ways2 K h)
  have e := c.step K h true (a.close K true true true .equal)
  exact e.step K h true ((a.extend K h).close K true true true .equal)

lemma built11 : Built (K.room.prod (K.room.prod (K.room.prod (tail K 4))))
    (earlyPath (latePath K 4)) (.eleven k p u) := by
  let a := ((regularEnd K h).extend K h).extend K h
  have b := (built4 K h).step K h false (a.close K false true true .shifted)
  have c := b.step K h false ((a.extend K h).close K false false true .regular)
  exact c.step K h false (((a.extend K h).extend K h).close K false false false .regular)

lemma built12 : Built (K.room.prod (K.room.prod (K.room.prod (tail K 5))))
    (earlyPath (latePath K 5)) (.twelve k p u) := by
  let a := ((regularEnd K h).extend K h).extend K h
  have b := (built4 K h).step K h true (a.close K true true true .shifted)
  let c := a.extend K h
  have f := b.step K h false (c.close K false true true .regular)
  have g := f.step K h false ((c.extend K h).close K false false true .regular)
  exact g.step K h false (((c.extend K h).extend K h).close K false false false .regular)

end Shannon.Five.Refined
