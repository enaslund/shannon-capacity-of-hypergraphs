module

public import F5AP.Ends
public import F5AP.SecondRow

/-!
# Two kinds of second mark

Marks before position six and marks from position six onward may
receive different continuations. We keep the continuations arbitrary
while proving the order in the positions to the right of a first mark.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

structure Parts (α : Type) where
  low : Set α
  high : Set α

structure Count where
  low : ℕ
  high : ℕ

namespace Count

def one (i : Bool) (x : ℕ) : Count := if i then ⟨0,x⟩ else ⟨x,0⟩
def join (a b : Count) : Count := ⟨a.low+b.low,a.high+b.high⟩
def mul (x : ℕ) (a : Count) : Count := ⟨x*a.low,x*a.high⟩
def bill (a : Count) (x y : ℕ) := a.low*x+a.high*y

end Count

namespace Parts
variable {α β : Type}

def one (i : Bool) (A : Set α) : Parts α := if i then ⟨∅,A⟩ else ⟨A,∅⟩
def join (A B : Parts α) : Parts α := ⟨A.low ∪ B.low,A.high ∪ B.high⟩
def prod (U : Set α) (A : Parts β) : Parts (α × β) := ⟨U ×ˢ A.low,U ×ˢ A.high⟩
def both (A : Parts α) := A.low ∪ A.high
def attach (A : Parts α) (X Y : Set β) := (A.low ×ˢ X) ∪ (A.high ×ˢ Y)

lemma sub (A : Parts α) (X Y : Set β) : A.attach X Y ⊆ A.both ×ˢ Set.univ :=
  Set.union_subset (Set.prod_mono Set.subset_union_left (Set.subset_univ _))
    (Set.prod_mono Set.subset_union_right (Set.subset_univ _))

@[simp] lemma one_both (i : Bool) (A : Set α) : (one i A).both = A := by
  cases i <;> simp [one,both]

@[simp] lemma join_both (A B : Parts α) : (A.join B).both = A.both ∪ B.both := by
  unfold both join
  exact Set.union_union_union_comm _ _ _ _

@[simp] lemma prod_both (U : Set α) (A : Parts β) :
    (prod U A).both = U ×ˢ A.both := Set.prod_union.symm

lemma attach_join (A B : Parts α) (X Y : Set β) :
    (A.join B).attach X Y = A.attach X Y ∪ B.attach X Y := by
  simp only [join,attach,Set.union_prod]
  exact Set.union_union_union_comm _ _ _ _

end Parts

variable {T : Graph} {v : Global T} {d e x y : ℕ} {a b : Count}
  {R : Room v d} {S : Room v e} {A B : Parts R.α} {C D U : Set R.α} {W : Set S.α}

def Painted (R : Room v d) (A : Parts R.α) (C : Set R.α) (a : Count) : Prop :=
  ∀ ⦃f x y⦄ {K : Room v f} {X Y : Set K.α}, K.Pays X x → K.Pays Y y →
    Order (R.prod K) (A.attach X Y) (C ×ˢ Set.univ) (a.bill x y)

namespace Painted

lemma one (i : Bool) (h : Order R U C x) : Painted R (.one i U) C (.one i x) := by
  intro f x y K X Y hx hy
  cases i <;> simp only [Parts.one,Count.one,Parts.attach,Count.bill,Bool.false_eq_true,
      ↓reduceIte,Set.empty_prod,Set.empty_union,Set.union_empty,zero_mul,zero_add,add_zero]
  · exact h.prod hx
  · exact h.prod hy

lemma shrink (h : Painted R A C a) (e : D ⊆ C) : Painted R A D a :=
  fun _ _ _ _ _ _ hx hy => (h hx hy).shrink (Set.prod_mono e Set.Subset.rfl)

lemma cons (h : Painted R A (B.both ∪ C) a) (k : Painted R B C b)
    (e : Apart A.both B.both (B.both ∪ C)) :
    Painted R (A.join B) C (a.join b) := by
  intro f x y K X Y hx hy
  have s : B.attach X Y ∪ (C ×ˢ Set.univ) ⊆ (B.both ∪ C) ×ˢ Set.univ := by
    rw [Set.union_prod]
    exact Set.union_subset_union (B.sub X Y) Set.Subset.rfl
  rw [Parts.attach_join,show (a.join b).bill x y = a.bill x y+b.bill x y by
    simp only [Count.join,Count.bill]; ring]
  exact .cons ((h hx hy).shrink s) (k hx hy) (e.fst.mono (A.sub X Y) (B.sub X Y) s)

lemma prepend {Z : Set S.α} (h : Painted R A C a) (w : S.Pays W x) :
    Painted (S.prod R) (.prod W A) (Z ×ˢ C) (.mul x a) := by
  intro f r s K X Y hx hy
  have o := (regroup_change S R K).order ((h hx hy).prepend (Y := Z) w)
  rw [Parts.attach,Set.prod_union,Set.preimage_union,ungroup,ungroup,ungroup] at o
  rw [show (Count.mul x a).bill r s = x*(a.bill r s) by simp only [Count.mul,Count.bill]; ring]
  exact o

end Painted
end Shannon.Five

/-!
## Varying the return pass

The set J covers the possible earlier return tails. Only the selected
tail needs to be compared with the tails that will still be used. This
avoids imposing a condition on two occurrences of the same earlier mark.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e u n g j : ℕ} {t : Count}
  {R : Room v d} {S : Room v e} {U N Z W W' : Set R.α}
  {V G J A B C F H : Set S.α} {D : Parts S.α}

structure March (S : Room v e) (V : Set S.α) (D : Parts S.α) (G J : Set S.α)
    (t : Count) : Prop where
  terms : Painted S D (V ∪ J) t
  forward : Apart G D.both (D.both ∪ V)
  backward : Apart D.both J V

def Parts.enter {α β : Type} (i : Bool) (U N : Set α) (A B : Set β) (D : Parts β) :=
  (one i (N ×ˢ A)).join ((prod U D).join (one i (N ×ˢ B)))

def Count.enter (i : Bool) (u n g j : ℕ) (t : Count) :=
  (one i (n*g)).join ((mul u t).join (one i (n*j)))

lemma Parts.enter_both {α β : Type} (i : Bool) (U N : Set α) (A B : Set β) (D : Parts β) :
    (D.enter i U N A B).both = (N ×ˢ (A ∪ B)) ∪ (U ×ˢ D.both) := by
  simp only [enter,join_both,one_both,prod_both,Set.prod_union,Set.union_assoc]
  rw [Set.union_comm (U ×ˢ D.both)]

lemma Parts.compatible {α β : Type} [AddCommMonoid α] [AddCommMonoid β]
    {U N W W' : Set α} {A B F H : Set β} {D : Parts β}
    (i : Bool) (h : Apart D.both F H) (p : Apart N W W') :
    Apart (D.enter i U N A B).both (W ×ˢ F) (W' ×ˢ H) := by
  rw [Parts.enter_both]
  exact p.fst.union h.snd

lemma March.extend (h : March S V D G J t) (i : Bool)
    (out : R.Pays U u) (m : R.Pays N n)
    (un : Apart U N N) (nn : Apart N N U) (zn : Apart Z N (N ∪ U)) (nw : Apart N W (N ∪ U))
    (take : Cut S A B g j) (fa : A ⊆ G) (fb : B ⊆ J) (fc : C ⊆ J)
    (cross : Apart D.both B C) :
    March (R.prod S) (U ×ˢ V) (D.enter i U N A B) (Z ×ˢ G) (W ×ˢ C) (t.enter i u n g j) := by
  have uf := h.forward.mono fa Set.Subset.rfl Set.Subset.rfl
  have bu := h.backward.mono Set.Subset.rfl fb Set.Subset.rfl
  refine ⟨?_,?_,?_⟩
  · apply Painted.cons
    · apply Painted.one
      simp only [Parts.join_both,Parts.prod_both,Parts.one_both]
      have ord := (take.front.prepend (Y := N) m).extra
        (nn.fst.mix (nn.fst.mix nw.l.flip.fst) :
          Apart (N ×ˢ A) (N ×ˢ A) ((U ×ˢ D.both) ∪ ((U ×ˢ V) ∪ (W ×ˢ C))))
      exact ord.shrink (by grind)
    · apply Painted.cons
      · apply (h.terms.prepend (Z := Set.univ) out).shrink
        rw [Parts.one_both]
        rintro _ (⟨_,hb⟩|⟨_,hv⟩|⟨_,hc⟩)
        · exact ⟨trivial,Or.inr (fb hb)⟩
        · exact ⟨trivial,Or.inl hv⟩
        · exact ⟨trivial,Or.inr (fc hc)⟩
      · exact .one i (.one (m.prod take.back) (nn.fst.mix nw.l.flip.fst))
      · rw [Parts.prod_both,Parts.one_both]
        exact un.fst.mix (bu.snd.mix cross.snd)
    · simp only [Parts.join_both,Parts.prod_both,Parts.one_both]
      rw [Set.union_assoc]
      exact (uf.l.snd.mix (nn.flip.fst.mix (uf.r.snd.mix nw.r.flip.fst))).left
        (nn.fst.mix (take.sep.snd.mix (nn.fst.mix nw.l.flip.fst)))
  · rw [Parts.enter_both]
    exact ((zn.l.fst.mix zn.r.fst).mix zn.r.fst).left
      ((zn.r.flip.fst.mix h.forward.l.snd).mix h.forward.r.snd)
  · rw [Parts.enter_both]
    exact nw.r.fst.union (h.backward.mono Set.Subset.rfl fc Set.Subset.rfl).snd

end Shannon.Five

/-!
## Supports and prices on the two passes

A path stores upper bounds on the sets of words. The early support
uses only Z, while the union of the two passes allows any return list.
The flag on a new position is true from position six onward. A late
mark seen from an earlier position then has an ordinary V there.
-/

namespace Shannon.Five.Refined
open Tensor Ends

structure Path (α : Type) extends Route α where
  early : Set α
  after : Set α
  second : Set α
  far : Set α
  relaxed : Set α

def returns := W ++ oneW.flatten ++ firstW.flatten ++ secondW.flatten

def terminal : Path (Tri × Tri) :=
  ⟨finishRoute,Rect.set early,Rect.set early ∪ Rect.set jAll,Rect.set center,Rect.set center,
    finishRoute.passive⟩

namespace Path

variable {α : Type}

def add (i : Bool) (r : Path α) : Path (Tri × α) where
  toRoute := r.toRoute.cons
  early := pts Z ×ˢ r.early
  after := pts (Z ++ returns) ×ˢ r.after
  second := (pts N ×ˢ r.after) ∪ (pts V ×ˢ r.second)
  far := if i then (pts N ×ˢ r.after) ∪ (pts V ×ˢ r.second) else pts V ×ˢ r.far
  relaxed := if i then pts L ×ˢ r.passive else anyLetter ×ˢ r.relaxed

structure Bounds (r : Path α) (D : Parts α) : Prop where
  both : D.both ⊆ r.second
  late : D.high ⊆ r.far

lemma Bounds.extend {r : Path α} {D : Parts α} {A B : Set α}
    (h : r.Bounds D) (i : Bool) (s : A ∪ B ⊆ r.after) :
    (r.add i).Bounds (D.enter i (pts V) (pts N) A B) := by
  have m : (D.enter i (pts V) (pts N) A B).both ⊆ (r.add i).second := by
    rw [Parts.enter_both]
    exact Set.union_subset_union (Set.prod_mono Set.Subset.rfl s) (Set.prod_mono Set.Subset.rfl h.both)
  refine ⟨m,?_⟩
  cases i
  · simp only [Parts.enter,Parts.join,Parts.one,Parts.prod,Path.add,Bool.false_eq_true,
      ↓reduceIte,Set.empty_union,Set.union_empty]
    exact Set.prod_mono Set.Subset.rfl h.late
  · exact Set.Subset.trans Set.subset_union_right m

end Path

variable {T : Graph} {v : Global T} {d e k p u : ℕ} {t : Count} {S : Room v e}
  {r : Path S.α} {D : Parts S.α} {J J' G F : Set S.α} {a b : ℕ}

def Ways (S : Room v e) (r : Path S.α) (t : Count) : Prop :=
  ∃ D, r.Bounds D ∧ Painted S D r.ordinary t

structure Progress (S : Room v e) (r : Path S.α) (D : Parts S.α) (J : Set S.α)
    (t : Count) : Prop where
  march : March S r.ordinary D r.early J t
  bounds : r.Bounds D
  next : J ⊆ r.after
  early : r.early ⊆ r.after

namespace Progress

lemma ways (h : Progress S r D J t) : Ways S r t :=
  ⟨D,h.bounds,h.march.terms.shrink Set.subset_union_left⟩

lemma restrict (h : Progress S r D J t) (hj : J' ⊆ J) : Progress S r D J' t :=
  ⟨⟨h.march.terms.shrink (Set.union_subset_union Set.Subset.rfl hj),h.march.forward,
    h.march.backward.mono Set.Subset.rfl hj Set.Subset.rfl⟩,
    h.bounds,hj.trans h.next,h.early⟩

lemma nw : Apart (pts N) (pts returns) (pts N ∪ pts V) := by
  rw [← pts_append]; exact checked (by decide +kernel)

lemma step (K : Lines v d k p) (h : Progress S r D J t) (i : Bool) (c : Cut S G F a b)
    (eg : G ⊆ r.early) (ej : F ⊆ J) (next : J' ⊆ J)
    (cross : Apart D.both F J') {w : List ℕ} (hw : pts w ⊆ pts returns) :
    Progress (K.room.prod S) (r.add i) (D.enter i (pts V) (pts N) G F)
      (pts w ×ˢ J') (t.enter i (36*k) (2*k) a b) := by
  have se := nw.mono Set.Subset.rfl hw Set.Subset.rfl
  refine ⟨h.march.extend i (K.toScale.plain V (by decide +kernel))
    (K.toScale.plain N (by decide)) (checked (by decide +kernel))
    (checked (by decide +kernel)) ?_ se c eg ej next cross,
    h.bounds.extend i (Set.union_subset (eg.trans h.early) (ej.trans h.next)),?_,?_⟩
  · rw [← pts_append]
    exact checked (by decide +kernel)
  · exact Set.prod_mono (by rw [pts_append]; exact hw.trans Set.subset_union_right)
      (next.trans h.next)
  · exact Set.prod_mono (by rw [pts_append]; exact Set.subset_union_left) h.early

lemma last (K : Lines v d k p) (h : Progress S r D J t) (i : Bool)
    (c : Cut S G F a b) (eg : G ⊆ r.early) (ej : F ⊆ J) :
    Ways (K.room.prod S) (r.add i) (t.enter i (36*k) (2*k) a b) :=
  (h.step K i c eg ej (Set.empty_subset J) .void (w := []) (by simp)).ways

end Progress

lemma initialPass (K : Lines v d k p) :
    Progress (K.room.prod K.room) terminal (.one true (Rect.set center)) (Rect.set jAll)
      (.one true (138*k*k)) := by
  refine ⟨⟨.one _ (center_order K),?_,?_⟩,⟨?_,Set.Subset.rfl⟩,Set.subset_union_right,
    Set.subset_union_left⟩
  · rw [Parts.one_both]; exact forward
  · rw [Parts.one_both]; exact backward
  · rw [Parts.one_both]; exact Set.Subset.rfl

end Shannon.Five.Refined

/-!
## Regular positions in a two-pass interval

Keep three possible transfers available. The mark put down now always
uses zero transfer. The other two choices are carried along for the
first two possible marks, which will be put down later.
-/

namespace Shannon.Five.Refined
open Tensor Ends

structure Totals where
  terms : Count
  early : Move → ℕ
  late : Move → ℕ

namespace Totals

def init (k p u : ℕ) : Totals :=
  ⟨.one true (138*k*k),Move.g k p,Move.j k p u⟩

def enter (k : ℕ) (i : Bool) (t : Totals) :=
  t.terms.enter i (36*k) (2*k) (t.early .normal) (t.late .normal)

def extend (k p u : ℕ) (t : Totals) : Totals :=
  ⟨t.enter k true,fun m => 29*k*t.early m, fun m => priceW k p u*t.late m⟩

end Totals

variable {T : Graph} {v : Global T} {d e k p u : ℕ} {S : Room v e} {r : Path S.α}
  {t : Totals}

structure Regular (S : Room v e) (r : Path S.α) (t : Totals) where
  D : Parts S.α
  G : Move → Set S.α
  J : Move → Set S.α
  state : Progress S r D (J .more) t.terms
  cut : ∀ i, i ≠ .single → Cut S (G i) (J i) (t.early i) (t.late i)
  early : ∀ i, G i ⊆ r.early
  late : ∀ i, i ≠ .single → J i ⊆ J .more
  base : Apart D.both (J .normal) (J .more)
  few : Apart D.both (J .few) (J .few)

variable (K : Lines v d k p)

def regularEnd (h : Eleven K u) : Regular (K.room.prod K.room) terminal (.init k p u) where
  D := .one true (Rect.set center)
  G := Move.front
  J := Move.back
  state := (initialPass K).restrict tailB
  cut i _ := i.cut K h
  early i := i.front_sub
  late i e := by
    cases i
    · exact tail0.trans tail33
    · exact tail33
    · exact Set.Subset.rfl
    · contradiction
  base := by rw [Parts.one_both]; exact same0
  few := by rw [Parts.one_both]; exact same33

lemma Cut.attach {X Y : Set S.α} {x y z w : ℕ} {R : Room v d} {Z W : Set R.α}
    (h : Cut S X Y x y) (f : R.Pays Z z) (g : R.Pays W w) :
    Cut (R.prod S) (Z ×ˢ X) (W ×ˢ Y) (z*x) (w*y) :=
  ⟨h.front.prepend f,g.prod h.back,h.sep.snd⟩

namespace Regular
variable (a : Regular S r t)

lemma normal : a.J .normal ⊆ a.J .more := a.late _ (by decide)

lemma zPay : K.room.Pays (pts Z) (29*k) := K.toScale.plain _ (by decide +kernel)

def extend (h : Eleven K u) (a : Regular S r t) :
    Regular (K.room.prod S) (r.add true) (t.extend k p u) where
  D := a.D.enter true (pts V) (pts N) (a.G .normal) (a.J .normal)
  G i := pts Z ×ˢ a.G i
  J i := pts W ×ˢ a.J i
  state := a.state.step K true (a.cut .normal (by decide)) (a.early _) a.normal
    Set.Subset.rfl a.base (pts_sub (by decide +kernel))
  cut i e := Cut.attach (a.cut i e) (zPay K) (h.payW K)
  early i := Set.prod_mono Set.Subset.rfl (a.early i)
  late i e := Set.prod_mono Set.Subset.rfl (a.late i e)
  base := Parts.compatible _ a.base (checked (by decide +kernel))
  few := Parts.compatible _ a.few (checked (by decide +kernel))

end Regular
end Shannon.Five.Refined

/-!
## The first possible second marks

Only these positions need the single and paired return lists. The first
two transfers are either both zero, both 33, or 0 followed by 34.
-/

namespace Shannon.Five.Refined
open Tensor Ends

def short1 (k p u : ℕ) :=
  (Totals.init k p u).terms.enter true (36*k) (2*k) (Move.g k p .single) (Move.j k p u .single)

def short2 (k p u : ℕ) :=
  ((Totals.init k p u).enter k true).enter true (36*k) (2*k)
    (29*k*Move.g k p .more) ((21*k+3*p)*Move.j k p u .more)

def Totals.close (k p : ℕ) (i j l : Bool) (f g : Move) (t : Totals) :=
  ((t.enter k l).enter j (36*k) (2*k) (29*k*t.early g) ((23*k+2*p)*t.late g)).enter
    i (36*k) (2*k) (29*k*(29*k*t.early f)) ((21*k+3*p)*((21*k+2*p)*t.late f))

inductive Allowed : Move → Move → Prop
  | regular : Allowed .normal .normal
  | shifted : Allowed .normal .more
  | equal : Allowed .few .few

variable {T : Graph} {v : Global T} {d e k p u : ℕ} {S : Room v e} {r : Path S.α}
  {t : Totals} {f g : Move} (K : Lines v d k p)

lemma ways1 (h : Eleven K u) :
    Ways (K.room.prod (K.room.prod K.room)) (terminal.add true) (short1 k p u) :=
  (initialPass K).last K true (Move.single.cut K h) Move.single.front_sub tailS

lemma ways2 (h : Eleven K u) :
    Ways (K.room.prod (K.room.prod (K.room.prod K.room))) ((terminal.add true).add true)
      (short2 k p u) := by
  let a := regularEnd K h
  have q := a.state.step K true (a.cut .normal (by decide)) (a.early _) a.normal
    Set.Subset.rfl a.base (w := oneW.flatten) (pts_sub (by decide +kernel))
  exact q.last K true (Cut.attach (a.cut .more (by decide)) (Regular.zPay K) (oneW_pay K))
    (Set.prod_mono Set.Subset.rfl (a.early _)) Set.Subset.rfl

lemma Regular.close (a : Regular S r t) (i j l : Bool) (ok : Allowed f g) :
    Ways (K.room.prod (K.room.prod (K.room.prod S))) (((r.add l).add j).add i)
      (t.close k p i j l f g) := by
  have hf : f ≠ .single := by cases ok <;> decide
  have hg : g ≠ .single := by cases ok <;> decide
  have comp : Apart a.D.both (a.J g) (a.J f) := by
    cases ok
    · exact a.base.mono Set.Subset.rfl Set.Subset.rfl a.normal
    · exact a.base.flip
    · exact a.few
  have h₃ := a.state.step K l (a.cut .normal (by decide)) (a.early _) a.normal
    Set.Subset.rfl a.base (w := firstW.flatten++secondW.flatten) (pts_sub (by decide +kernel))
  have h₂ := h₃.step K j (Cut.attach (a.cut g hg) (Regular.zPay K) (secondW_pay K))
    (Set.prod_mono Set.Subset.rfl (a.early g))
    (Set.prod_mono (pts_sub (by decide +kernel)) (a.late _ hg))
    (Set.prod_mono (pts_sub (l := firstW.flatten) (by decide +kernel)) (a.late _ hf))
    (Parts.compatible l comp (checked (by decide +kernel)))
    (w := oneW.flatten) (pts_sub (by decide +kernel))
  exact h₂.last K i (Cut.attach (Cut.attach (a.cut f hf) (Regular.zPay K) (firstW_pay K))
    (Regular.zPay K) (oneW_pay K))
    (Set.prod_mono Set.Subset.rfl (Set.prod_mono Set.Subset.rfl (a.early f))) Set.Subset.rfl

end Shannon.Five.Refined
