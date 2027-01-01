module

public import F5AP.Passes

/-!
# Pricing a subset of a given support

For the first row it is convenient to retain a cover of a paid set.
For example, we can bound all the possible return lists by the same
set in a mixed comparison, even though their orders differ.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e f a b : ℕ}
  {R : Room v d} {S : Room v e} {K : Room v f}
  {A B C : Set R.α} {X : Set S.α}

def Has (R : Room v d) (A : Set R.α) (a : ℕ) : Prop :=
  ∃ D ⊆ A, R.Pays D a

lemma Room.Pays.has (h : R.Pays A a) : Has R A a := ⟨_,Set.Subset.rfl,h⟩

namespace Has

lemma mono (h : Has R A a) (s : A ⊆ B) : Has R B a := by
  obtain ⟨D,i,h⟩ := h
  exact ⟨D,i.trans s,h⟩

lemma add (h : Has R A a) (g : Has R B b) (l : Apart A A B) (r : Apart A B B) :
    Has R (A ∪ B) (a+b) := by
  obtain ⟨_,i,h⟩ := h
  obtain ⟨_,j,g⟩ := g
  exact ⟨_,Set.union_subset_union i j,h.add g (l.mono i i j) (r.mono i j j)⟩

lemma prepend (h : Has R B b) (o : Order R A C a) (s : B ⊆ C) (e : Apart A B B) :
    Has R (A ∪ B) (a+b) := by
  obtain ⟨_,i,h⟩ := h
  exact ⟨_,Set.union_subset_union Set.Subset.rfl i,
    (o.shrink (i.trans s)).before h (e.mono Set.Subset.rfl i i)⟩

lemma pull {F : R.α → S.α} (h : Has S X b) (c : Change R S F) : Has R (F ⁻¹' X) b := by
  obtain ⟨_,i,h⟩ := h
  exact ⟨_,Set.preimage_mono i,c.pay h⟩

lemma shuffle {A : Set (S.α × R.α × K.α)} (h : Has (S.prod (R.prod K)) A a) :
    Has ((R.prod S).prod K) (Five.shuffle ⁻¹' A) a := by
  obtain ⟨_,i,h⟩ := h
  exact ⟨_,Set.preimage_mono i,h.shuffle⟩

end Has

def insertAt {α β γ : Type} (x : β × α × γ) := ((x.2.1,x.1),x.2.2)

lemma uninsert {α β γ : Type} (A : Set α) (B : Set β) (C : Set γ) :
    insertAt ⁻¹' ((A ×ˢ B) ×ˢ C) = B ×ˢ (A ×ˢ C) := by
  ext; simp only [insertAt,Set.mem_preimage,Set.mem_prod]; tauto

lemma insert_change (R : Room v d) (S : Room v e) (K : Room v f) :
    Change (S.prod (R.prod K)) ((R.prod S).prod K) insertAt :=
  ⟨fun _ _ => rfl,⟨shuffle,fun _ => rfl⟩,fun _ h => ⟨h.1.2,h.1.1,h.2⟩,by
    change S.unit * (R.unit * K.unit) = R.unit * S.unit * K.unit
    ring⟩

end Shannon.Five

/-!
## The first row with a deferred closing term

The shape of an interval records unmarked, single and double marks.
Some single marks are saved for the very end. An old saved mark uses
the carry set throughout this interval. Keeping the price of the whole
closing term as an input permits an arbitrary order within that term.
-/

namespace Shannon.Five.Refined
open Tensor

structure Shape (α : Type) where
  plain : Set α
  single : Set α
  saved : Set α
  carry : Set α
  double : Parts α

/-- The point counts in a shape, with deferred single marks excluded
from the single count. -/
structure Size where
  plain : ℕ
  single : ℕ
  saved : ℕ
  carry : ℕ
  ordinary : ℕ
  double : Count

/-- Six possible continuations, including earlier saved marks. -/
structure Ending (α : Type) where
  plain : Set α
  single : Set α
  saved : Set α
  old : Set α
  low : Set α
  high : Set α

namespace Ending

variable {α β : Type}

def singles (y : Ending α) := y.single ∪ y.saved
def none (y : Ending α) := y.singles ∪ (y.plain ∪ y.old)
def both (y : Ending α) := y.low ∪ y.high

def extend (y : Ending α) (U H T K : Set β) : Ending (β × α) :=
  ⟨U ×ˢ y.plain,U ×ˢ y.single,U ×ˢ y.saved,(T ×ˢ y.saved) ∪ (K ×ˢ y.old),
    H ×ˢ y.low,H ×ˢ y.high⟩

end Ending

namespace Shape

variable {α β : Type}

def marked (x : Shape α) := x.single ∪ x.double.both
def any (x : Shape α) := x.plain ∪ x.marked

def extend (x : Shape α) (r : Path α) (U M H T K : Set β) : Shape (β × α) where
  plain := U ×ˢ x.plain
  single := (M ×ˢ r.ordinary) ∪ (U ×ˢ x.single)
  saved := (T ×ˢ x.carry) ∪ (U ×ˢ x.saved)
  carry := K ×ˢ x.carry
  double := ⟨(M ×ˢ r.second) ∪ (H ×ˢ x.double.low),(M ×ˢ r.far) ∪ (H ×ˢ x.double.high)⟩

def closing (x : Shape α) (y : Ending β) :=
  ((x.saved ×ˢ y.saved) ∪ (x.plain ×ˢ y.plain)) ∪ (x.carry ×ˢ y.old)

def total (x : Shape α) (y : Ending β) :=
  x.double.attach y.low y.high ∪
    ((x.single ×ˢ y.singles) ∪ ((x.plain ×ˢ y.plain) ∪ (x.carry ×ˢ y.old)))

end Shape

def Size.extend (z : Size) (r m u h t k : ℕ) (w : Count) : Size where
  plain := r*z.plain
  single := (m*z.ordinary-t*z.carry)+r*z.single
  saved := t*z.carry+r*z.saved
  carry := k*z.carry
  ordinary := u*z.ordinary
  double := (w.mul m).join (z.double.mul h)

variable {T : Graph} {v : Global T} {d e f a b c i j : ℕ}
  {R : Room v d} {S : Room v e} {P : Room v f}

structure Conditions (P : Room v f) (y : Ending P.α) (a b c : ℕ) : Prop where
  one : P.Pays y.single a
  low : P.Pays y.low b
  high : P.Pays y.high c
  finish : Apart y.single y.plain y.plain
  old : Apart y.single y.old y.old
  cross : Apart y.both y.none y.none

def FirstRow (R : Room v d) (x : Shape R.α) (z : Size) : Prop :=
  ∀ ⦃f a b c i⦄ {P : Room v f} {y : Ending P.α}, Conditions P y a b c →
    Has (R.prod P) (x.closing y) i →
    Has (R.prod P) (x.total y) (z.double.bill b c+(z.single*a+i))

variable {y : Ending P.α} {U H M Q K : Set S.α} {r h : ℕ}

lemma Conditions.extend (w : Conditions P y a b c) (hu : S.Pays U r) (hh : S.Pays H h)
    (uq : Apart U Q Q) (uk : Apart U Q K) :
    Conditions (S.prod P) (y.extend U H Q K) (r*a) (h*b) (h*c) := by
  have ys : (y.extend U H Q K).none ⊆ Set.univ ×ˢ y.none := by
    simp only [Ending.none,Ending.extend,Ending.singles,Set.subset_def,Set.mem_union,Set.mem_prod,
      Set.mem_univ,true_and]
    grind
  refine ⟨hu.prod w.one,hh.prod w.low,hh.prod w.high,w.finish.snd,
    uq.fst.split uk.fst w.old.snd,?_⟩
  have e : (y.extend U H Q K).both ⊆ Set.univ ×ˢ y.both := by
    simp only [Ending.both,Ending.extend,← Set.prod_union]
    exact Set.prod_mono (Set.subset_univ _) Set.Subset.rfl
  exact w.cross.snd.mono e ys ys

variable {x : Shape R.α} {z : Size} {t : Path R.α}

lemma FirstRow.older (old : FirstRow R x z) (w : Conditions P y a b c)
    (hu : S.Pays U r) (hh : S.Pays H h) (uq : Apart U Q Q) (uk : Apart U Q K)
    (f : Has ((S.prod R).prod P) ((x.extend t U M H Q K).closing y) i) :
    Has ((S.prod R).prod P)
      (shuffle ⁻¹' x.total (y.extend U H Q K)) (z.double.bill (h*b) (h*c)+(z.single*(r*a)+i)) := by
  have m := f.pull (insert_change S R P)
  simp only [Shape.closing,Shape.extend,Set.union_prod,Set.preimage_union,uninsert] at m
  have l := old (w.extend hu hh uq uk) (i := i)
  apply Has.shuffle
  apply l
  simp only [Ending.extend,Shape.closing,Set.prod_union]
  exact m.mono (by grind)

end Shannon.Five.Refined

/-!
## Mixed comparisons at a new first mark

Words with a later first mark have U or H in this position. A saved
word coming from a previous position has K. For two such endpoints
use the exclusion on the continuations. With just one K the checks
on the new position suffice.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d a b : ℕ} {R : Room v d}
  {A B C D X : Set R.α}

lemma Has.insert (w : Has R X b) (o : Order R D B a) (hx : X ⊆ B ∪ C)
    (hd : D ⊆ A) (hb : B ⊆ A) (mixed : Apart A A C) (bb : Apart D B B) (cc : Apart D C C) :
    Has R (D ∪ X) (a+b) :=
  w.prepend (o.extra (mixed.mono hd hd Set.Subset.rfl)) hx
    ((bb.split (mixed.mono hd hb Set.Subset.rfl) cc).mono Set.Subset.rfl hx hx)

namespace Refined

variable {α β γ : Type}
  (x : Shape β) (y : Ending γ) {U M H Q K : Set α}

def past (U H K : Set α) :=
  ((H ×ˢ x.double.both) ×ˢ y.both) ∪ (((U ×ˢ x.single) ×ˢ y.singles) ∪
    (((U ×ˢ x.plain) ×ˢ y.plain) ∪ ((K ×ˢ x.carry) ×ˢ y.old)))

def prior (U H Q K : Set α) := shuffle ⁻¹' x.total (y.extend U H Q K)

lemma prior_sub : prior x y U H Q K ⊆ ((Q ×ˢ x.carry) ×ˢ y.saved) ∪ past x y U H K := by
  intro z
  simp only [prior,past,Shape.total,Parts.attach,Parts.both,Ending.extend,Ending.singles,
    Ending.both,Set.mem_preimage,shuffle,Set.mem_union,Set.mem_prod]
  grind

def over (M : Set α) (β γ : Type) := (M ×ˢ (Set.univ : Set β)) ×ˢ (Set.univ : Set γ)

lemma over_sub {V : Set β} {Y : Set γ} (h : Q ⊆ M) : (Q ×ˢ V) ×ˢ Y ⊆ over M β γ :=
  Set.prod_mono (Set.prod_mono h (Set.subset_univ _)) (Set.subset_univ _)

variable [AddCommMonoid α] [AddCommMonoid β] [AddCommMonoid γ]

lemma mixed (h : Apart M M (U ∪ (H ∪ K))) :
    Apart (over M β γ) (over M β γ) (past x y U H K) :=
  h.r.l.fst.fst.mix (h.l.fst.fst.mix (h.l.fst.fst.mix h.r.r.fst.fst))

variable {x y} {V D : Set β}

lemma old_double (h : Apart D x.double.both x.any) (mk : Apart M K H)
    (z : Apart y.both y.none y.none) :
    Apart ((M ×ˢ D) ×ˢ y.both) (past x y U H K) (past x y U H K) := by
  have e : ((U ×ˢ x.single) ×ˢ y.singles) ∪
      (((U ×ˢ x.plain) ×ˢ y.plain) ∪ ((K ×ˢ x.carry) ×ˢ y.old)) ⊆ Set.univ ×ˢ y.none := by
    intro w
    simp only [Set.mem_union,Set.mem_prod,Set.mem_univ,Ending.none]
    grind
  exact h.r.r.snd.fst.split
    (h.r.l.snd.fst.mix (h.l.snd.fst.mix mk.flip.fst.fst))
    (z.snd.mono Set.Subset.rfl e e)

lemma old_single (h : Apart V x.marked x.any) (mk : Apart M K (U ∪ H))
    (p : Apart y.single y.plain y.plain) (o : Apart y.single y.old y.old) :
    Apart ((M ×ˢ V) ×ˢ y.single) (past x y U H K) (past x y U H K) := by
  have a := h.r.flip.l.flip
  have b := h.r.flip.r.flip
  exact b.r.snd.fst.split
    (b.l.snd.fst.mix (h.l.flip.r.flip.snd.fst.mix mk.r.flip.fst.fst))
    (a.l.snd.fst.split (h.l.flip.l.flip.snd.fst.mix mk.l.flip.fst.fst)
      (p.snd.split mk.l.flip.fst.fst o.snd))

end Refined
end Shannon.Five

/-!
## Adding a first mark

Insert the residual part of the new single marks just before the old
terms, then insert the double marks in front of these. The full list
is stored by its support, so the part deferred to the closing order
can be included in the same single-mark cover.
-/

namespace Shannon.Five.Refined
open Tensor

variable {T : Graph} {v : Global T} {d e f a b c i j : ℕ}
  {R : Room v d} {S : Room v e} {P : Room v f}
  {x : Shape R.α} {y : Ending P.α} {z : Size} {t : Path R.α}
  {U M H Q K : Set S.α} {r m h u l : ℕ} {w : Count}

lemma insert_single (old : Has ((S.prod R).prod P) (prior x y U H Q K) i)
    (hy : Conditions P y a b c) (hm : Final S M Q m u)
    (ht : Final R t.ordinary x.carry j l)
    (vv : Apart t.ordinary x.marked x.any)
    (mm : Apart M M (U ∪ (H ∪ K))) (mk : Apart M K (U ∪ H)) :
    Has ((S.prod R).prod P)
      (((M ×ˢ t.ordinary) ×ˢ y.single) ∪ prior x y U H Q K) ((m*j-u*l)*a+i) := by
  obtain ⟨D,r,hd,hr,g⟩ := hm.prod ht
  have ds : D ⊆ M ×ˢ t.ordinary := by rw [← hd]; exact Set.subset_union_left
  have q := (g.front.prod (Y := y.saved) hy.one)
  have small := Set.prod_mono ds (Set.Subset.refl y.single)
  have seg := mixed x y mm
  have add := old.insert q (prior_sub x y)
    (small.trans (over_sub Set.Subset.rfl)) (over_sub hm.sub) seg g.sep.fst
    ((old_single vv mk hy.finish hy.old).mono small Set.Subset.rfl Set.Subset.rfl)
  rw [← hr,Nat.add_sub_cancel]
  exact add.mono (Set.union_subset_union small Set.Subset.rfl)

lemma insert_double (old : Has ((S.prod R).prod P)
    (((M ×ˢ t.ordinary) ×ˢ y.single) ∪ prior x y U H Q K) i)
    (hy : Conditions P y a b c) (hm : Final S M Q m u)
    (ht : Final R t.ordinary x.carry j l)
    (vv : Apart t.second x.double.both x.any)
    (mm : Apart M M (U ∪ (H ∪ K))) (mk : Apart M K (U ∪ H))
    (p : Ways R t w) :
    Has ((S.prod R).prod P) ((x.extend t U M H Q K).total y) (m*w.bill b c+i) := by
  obtain ⟨D,bd,pd⟩ := p
  have o := (regroup_change S R P).order ((pd hy.low hy.high).prepend (Y := M) hm.total)
  rw [Parts.attach,Set.prod_union,Set.preimage_union,ungroup,ungroup,ungroup] at o
  have sub : ((M ×ˢ D.low) ×ˢ y.low) ∪ ((M ×ˢ D.high) ×ˢ y.high) ⊆
      (M ×ˢ t.second) ×ˢ y.both := by
    exact Set.union_subset
      (Set.prod_mono (Set.prod_mono Set.Subset.rfl
        (Set.Subset.trans Set.subset_union_left bd.both)) Set.subset_union_left)
      (Set.prod_mono (Set.prod_mono Set.Subset.rfl
        (Set.Subset.trans Set.subset_union_right bd.both)) Set.subset_union_right)
  have cover : ((M ×ˢ t.ordinary) ×ˢ y.single) ∪ prior x y U H Q K ⊆
      ((M ×ˢ t.ordinary) ×ˢ y.singles) ∪ past x y U H K :=
    Set.union_subset
      ((Set.prod_mono Set.Subset.rfl Set.subset_union_left).trans Set.subset_union_left)
      ((prior_sub x y).trans (Set.union_subset_union
        (Set.prod_mono (Set.prod_mono hm.sub ht.sub) Set.subset_union_right) Set.Subset.rfl))
  have s := o.shrink (Set.prod_mono Set.Subset.rfl (Set.subset_univ y.singles))
  have q := old.insert s cover (sub.trans (over_sub Set.Subset.rfl)) (over_sub Set.Subset.rfl)
    (mixed x y mm) (hy.cross.l.flip.l.snd.mono sub Set.Subset.rfl Set.Subset.rfl)
    ((old_double vv mk.r hy.cross).mono sub Set.Subset.rfl Set.Subset.rfl)
  apply q.mono
  intro z
  have lo : D.low ⊆ t.second := Set.Subset.trans Set.subset_union_left bd.both
  have hi := bd.late
  have low : z.1.2 ∈ D.low → z.1.2 ∈ t.second := fun h => lo h
  have high : z.1.2 ∈ D.high → z.1.2 ∈ t.far := fun h => hi h
  have keep : z.1.1 ∈ Q → z.1.2 ∈ x.carry → z.1.1 ∈ M ∧ z.1.2 ∈ t.ordinary :=
    fun h j => ⟨hm.sub h,ht.sub j⟩
  simp only [Shape.total,Shape.extend,Parts.attach,prior,Ending.extend,Ending.singles,
    Set.mem_preimage,shuffle,Set.mem_union,Set.mem_prod]
  grind

lemma FirstRow.extend (old : FirstRow R x z) (hu : S.Pays U r) (hh : S.Pays H h)
    (hm : Final S M Q m u) (ht : Final R t.ordinary x.carry z.ordinary z.carry)
    (vv : Apart t.ordinary x.marked x.any) (dd : Apart t.second x.double.both x.any)
    (mm : Apart M M (U ∪ (H ∪ K))) (mk : Apart M K (U ∪ H))
    (uq : Apart U Q Q) (uk : Apart U Q K) (p : Ways R t w) (k : ℕ) :
    FirstRow (S.prod R) (x.extend t U M H Q K) (z.extend r m (36*k) h u (6*k) w) := by
  intro f a b c i P y hy last
  have h₀ := old.older hy hu hh uq uk last
  have h₁ := insert_single h₀ hy hm ht vv mm mk
  have h₂ := insert_double h₁ hy hm ht dd mm mk p
  convert h₂ using 1
  simp only [Size.extend,Count.join,Count.mul,Count.bill]
  ring

end Shannon.Five.Refined
