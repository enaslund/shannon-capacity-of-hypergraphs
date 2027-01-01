module

public import F5AP.Grid

/-!
# Extending an active final part

Write the old markers as P, S and the old ordinary list as D, G.
The new markers are I, J. The active group S can use a larger
alphabet split into bands X, Y, Z around these two markers.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e a b p s g r k u x y z : ℕ}
  {R : Room v d} {K : Room v e}

/-- P is already fixed, S can gain another band at the next position. -/
structure Active (R : Room v d) (P S A : Set R.α) (p s : ℕ) : Prop where
  passive : Lead R P S A p
  pay : R.Pays S s
  ss : Apart S S A

structure Bands (K : Room v e) (U I J V X Y Z : Set K.α) (r k u x y z : ℕ) : Prop where
  ordinary : K.Pays U r
  outside : K.Pays V u
  first : K.Pays I k
  second : K.Pays J k
  early : Cut K X (Y ∪ Z) x (y+z)
  late : Cut K Y Z y z
  mm : Apart (I ∪ J) (I ∪ J) U
  ii : Apart I I J
  ij : Apart I J J
  vm : Apart V (I ∪ J) ((I ∪ J) ∪ U)
  xm : Apart X (I ∪ J) ((I ∪ J) ∪ U)
  yj : Apart Y J (J ∪ U)
  iy : Apart I (Y ∪ Z) ((I ∪ J) ∪ U ∪ (Y ∪ Z))
  jz : Apart J Z (J ∪ U ∪ Z)
  zj : Apart Z J (J ∪ U)

variable {D G A P S : Set R.α} {U I J V X Y Z : Set K.α}

lemma Active.order (h : Active R P S A p s) : Order R (P ∪ S) A (p+s) :=
  h.passive.close (.one h.pay h.ss)

namespace Bands

variable (f : Bands K U I J V X Y Z r k u x y z)
include f

/-- The first new marker over the initial piece of the old ordinary list.
The corresponding marker over G is still to come. -/
lemma insert (t : Cut R D G a g) :
    Lead (R.prod K) (D ×ˢ I)
      ((S ×ˢ (Y ∪ Z)) ∪ ((G ×ˢ I) ∪ ((D ∪ G) ×ˢ J))) ((D ∪ G) ×ˢ U) (a*k) := by
  have im := f.mm.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have iy := f.iy.l.l.l.flip
  have ii := im.flip.l.flip
  have ij := im.flip.r.flip
  refine ⟨?_, ?_⟩
  · have ord := (t.front.prod (Y := I) f.first).extra
      (iy.snd.mix (f.ii.snd.mix ii.snd) :
        Apart (D ×ˢ I) (D ×ˢ I) ((S ×ˢ (Y ∪ Z)) ∪ (((D ∪ G) ×ˢ J) ∪ ((D ∪ G) ×ˢ U))))
    exact ord.shrink (by grind)
  · exact ((f.iy.r.snd.mix (f.iy.l.l.l.snd.mix f.iy.l.l.r.snd)).mix f.iy.l.r.snd).left
      (((iy.snd.mix (t.sep.fst.mix f.ii.snd)).mix ii.snd).left
        ((f.iy.l.l.r.flip.snd.mix (f.ii.flip.snd.mix f.ij.snd)).mix ij.snd))

/-- The final three pieces of this order will be active again. -/
lemma tail (ha : R.Pays A a) (hs : R.Pays S s) (hg : R.Pays G g)
    (ga : G ⊆ A) (ss : Apart S S A) (sg : Apart S G A) :
    (R.prod K).Pays ((S ×ˢ Z) ∪ ((G ×ˢ I) ∪ (A ×ˢ J))) (s*z+(g*k+a*k)) := by
  have ag := ss.mono Set.Subset.rfl Set.Subset.rfl ga
  have gg := sg.mono Set.Subset.rfl Set.Subset.rfl ga
  exact (hs.prod f.late.back).add
    ((hg.prod f.first).add (ha.prod f.second) f.ii.snd f.ij.snd)
    (ag.fst.mix ss.fst)
    (gg.fst.split sg.fst f.zj.l.snd)

lemma strong (ss : Apart S S A) (sg : Apart S G A) :
    Apart ((S ×ˢ Z) ∪ ((G ×ˢ I) ∪ (A ×ˢ J))) ((S ×ˢ Z) ∪ ((G ×ˢ I) ∪ (A ×ˢ J)))
      (A ×ˢ U) := by
  have im := f.mm.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have jm := f.mm.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl
  exact (ss.fst.left (sg.fst.left f.zj.r.snd)).union
    ((f.iy.l.r.flip.r.flip.snd.left (im.flip.l.flip.snd.left im.flip.r.flip.snd)).union
      (f.jz.l.r.snd.left (jm.flip.l.flip.snd.left jm.flip.r.flip.snd)))

end Bands

namespace Active

def nextP (P S D : Set R.α) (V X I Y : Set K.α) :=
  (P ×ˢ V) ∪ ((S ×ˢ X) ∪ ((D ×ˢ I) ∪ (S ×ˢ Y)))

def nextS (S D G : Set R.α) (Z I J : Set K.α) :=
  (S ×ˢ Z) ∪ ((G ×ˢ I) ∪ ((D ∪ G) ×ˢ J))

theorem extend (h : Active R P S (D ∪ G) p s) (t : Cut R D G a g)
    (sg : Apart S G (D ∪ G)) (f : Bands K U I J V X Y Z r k u x y z) :
    Active (R.prod K) (nextP P S D V X I Y) (nextS S D G Z I J)
      ((D ∪ G) ×ˢ U) (p*u+(s*x+(a*k+s*y))) (s*z+(g*k+(a+g)*k)) := by
  refine ⟨?_, f.tail t.pays h.pay t.back Set.subset_union_right h.ss sg, f.strong h.ss sg⟩
  unfold nextP nextS
  apply Lead.cons
  · apply (h.passive.passive (Q := X ∪ (Y ∪ Z)) f.outside f.vm).shrink
    simp only [Set.prod_union, Set.union_prod]
    grind
  apply Lead.cons
  · apply (f.early.band (J := I) h.pay h.ss Set.subset_union_right sg f.xm).shrink
    simp only [Set.prod_union, Set.union_prod]
    grind
  apply Lead.cons
  · apply (f.insert (S := S) t).shrink
    rw [Set.prod_union]
    grind
  · exact f.late.band h.pay h.ss Set.subset_union_right sg f.yj

lemma support :
    nextP P S D V X I Y ∪ nextS S D G Z I J =
      (P ×ˢ V) ∪ ((S ×ˢ (X ∪ (Y ∪ Z))) ∪ ((D ∪ G) ×ˢ (I ∪ J))) := by
  simp only [nextP, nextS, Set.prod_union, Set.union_prod]
  grind

end Active

end Shannon.Five

/-!
## Following the active price

A stage records the total marker price and the part still active. Only a
cover of the whole marker set is needed for comparisons with the other row.
Reordering the active set or the ordinary set does not change the cover.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e f a b c g q s k p : ℕ}
  {R : Room v d} {K : Room v e} {L : Room v f}
  {A G H P S D : Set R.α} {U I J W X Y Z : Set K.α}

lemma Final.regroup {A B : Set (R.α × K.α × L.α)}
    (h : Final (R.prod (K.prod L)) A B a b) :
    Final ((R.prod K).prod L) (Five.regroup ⁻¹' A) (Five.regroup ⁻¹' B) a b :=
  (regroup_change R K L).final h

lemma Final.pair {V : Set L.α} {F : Set (K.α × L.α)}
    (h : Final R A G a g) (t : Final (K.prod L) (U ×ˢ V) F b c) :
    Final ((R.prod K).prod L) ((A ×ˢ U) ×ˢ V) (Five.regroup ⁻¹' (G ×ˢ F)) (a*b) (g*c) := by
  rw [← ungroup]
  exact (h.prod t).regroup

/-- Each of the two repeating letters has one punctured line in the first band. -/
abbrev Position (K : Room v e) (U I J W X Y Z : Set K.α) (k p : ℕ) :=
  Bands K U I J W X Y Z (36*k) k (36*k) (21*k+p) (1*k) (11*k)

/-- Superset H of all markers, active set S, ordinary set A. -/
def Stage (R : Room v d) (A H S : Set R.α) (q s : ℕ) : Prop :=
  ∃ P i, Active R P S A i s ∧ P ∪ S ⊆ H ∧ i+s = q

namespace Stage

lemma start (hm : R.Pays S s) (h : Apart S S A) : Stage R A S S s s :=
  ⟨∅,0,⟨⟨.one R.empty .empty, .empty⟩,hm,h⟩,by simp,zero_add s⟩

lemma protect (h : Stage R A H S q s) : Apart S S A := by
  obtain ⟨_,_,h,_⟩ := h
  exact h.ss

lemma widen (h : Stage R A H S q s) (e : H ⊆ D) : Stage R A D S q s := by
  obtain ⟨P,i,h,c,t⟩ := h
  exact ⟨P,i,h,c.trans e,t⟩

lemma trim (h : Stage R A H S q s) (t : Final R S G s g) : Stage R A H G q g := by
  obtain ⟨P,i,h,hc,rfl⟩ := h
  obtain ⟨D,j,rfl,rfl,t⟩ := t
  have d := h.ss.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have f : Lead R D G A j := ⟨t.front.extra d.flip.l.flip, t.sep.mix d.flip.r.flip⟩
  exact ⟨P ∪ D,i+j,⟨h.passive.cons f,t.back,
    h.ss.mono Set.subset_union_right Set.subset_union_right Set.Subset.rfl⟩,
    by rw [Set.union_assoc]; exact hc,add_assoc _ _ _⟩

lemma finish (h : Stage R A H S q s) (ha : R.Pays A a) :
    ∃ M ⊆ H, Markers R M A q a := by
  obtain ⟨P,i,h,hc,rfl⟩ := h
  exact ⟨P ∪ S,hc,h.order.markers ha⟩

def live {α β : Type} (A G S : Set α) (I J Z : Set β) :=
  (S ×ˢ Z) ∪ ((G ×ˢ I) ∪ (A ×ˢ J))

def cover {α β : Type} (A H S : Set α) (M W B : Set β) :=
  (H ×ˢ W) ∪ ((S ×ˢ B) ∪ (A ×ˢ M))

def gain (k p a q s : ℕ) := q*(36*k)+s*(p-3*k)+2*a*k
def active (k a g s : ℕ) := s*(11*k)+(g*k+a*k)

lemma step (h : Stage R A H S q s) (t : Final R A G a g) (sg : Apart S G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Stage (R.prod K) (A ×ˢ U) (cover A H S (I ∪ J) W (X ∪ (Y ∪ Z)))
      (live A G S I J Z) (gain k p a q s) (active k a g s) := by
  obtain ⟨P,i,h,hc,rfl⟩ := h
  obtain ⟨D,r,rfl,rfl,t⟩ := t
  refine ⟨_,_,h.extend t sg f, ?_, ?_⟩
  · change Active.nextP P S D W X I Y ∪ Active.nextS S D G Z I J ⊆ _
    rw [Active.support]
    exact Set.union_subset_union
      (Set.prod_mono (Set.Subset.trans Set.subset_union_left hc) Set.Subset.rfl) Set.Subset.rfl
  · unfold gain active
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    ring

lemma guard (sg : Apart S G A) {F : Set K.α} (mf : Apart (I ∪ J) F U) :
    Apart (live A G S I J Z) (G ×ˢ F) (A ×ˢ U) :=
  sg.fst.union ((mf.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl).snd.union
    (mf.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl).snd)

lemma outside (hs : S ⊆ H) (e : Apart P H (H ∪ A)) (m : Apart W I (I ∪ U)) :
    Apart (P ×ˢ W) (cover A H S I W X) (cover A H S I W X ∪ (A ×ˢ U)) := by
  have r : cover A H S I W X ⊆ (H ×ˢ Set.univ) ∪ (A ×ˢ I) := by
    rintro _ (⟨h,_⟩|⟨s,_⟩|q)
    · exact Or.inl ⟨h,trivial⟩
    · exact Or.inl ⟨hs s,trivial⟩
    · exact Or.inr q
  exact ((e.l.fst.mix e.r.fst).mix e.r.fst |>.left
    ((e.r.flip.fst.mix m.l.snd).mix m.r.snd)).mono Set.Subset.rfl r
      (Set.union_subset_union r Set.Subset.rfl)

end Stage
end Shannon.Five

/-!
## Runs of upper positions

After the first two positions, append pairs of equal positions. Within a
pair we use the product of the old distinguished set with a one-position
suffix, then with the prescribed two-position suffix.
-/

namespace Shannon.Five
open Tensor Stage

variable {T : Graph} {v : Global T} {d e a b g q s k p n : ℕ}
  {R : Room v d} {K : Room v e} {A G S H O : Set R.α} {U F I J W X Y Z : Set K.α}

lemma Stage.sub (h : Stage R A H S q s) : S ⊆ H := by
  obtain ⟨_,_,_,h,_⟩ := h
  exact Set.Subset.trans Set.subset_union_right h

lemma Stage.guardPair (sg : Apart S G A) {D : Set (K.α × K.α)}
    (e : Apart (live U F (I ∪ J) I J Z) D (U ×ˢ U)) :
    Apart (live (A ×ˢ U) (G ×ˢ F) (live A G S I J Z) I J Z)
      (regroup ⁻¹' (G ×ˢ D)) ((A ×ˢ U) ×ˢ U) := by
  rintro ⟨⟨y,i⟩,j⟩ ⟨⟨x,r⟩,t⟩ ⟨⟨z,l⟩,m⟩ hy ⟨hg,hd⟩ ⟨⟨ha,hl⟩,hm⟩ eq
  have h := congrArg (fun a : (R.α × K.α) × K.α => (a.1.2,a.2)) eq
  suffices (i,j) ∈ live U F (I ∪ J) I J Z from e (x := (r,t)) (z := (l,m)) this hd ⟨hl,hm⟩ h
  rcases hy with ⟨⟨hs,_⟩|⟨_,hi⟩|⟨_,hj⟩,hz⟩|⟨⟨_,hf⟩,hi⟩|⟨⟨_,hu⟩,hj⟩
  · exact (sg hs hg ha (congrArg (fun a => a.1.1) eq)).elim
  · exact Or.inl ⟨Or.inl hi,hz⟩
  · exact Or.inl ⟨Or.inr hj,hz⟩
  · exact Or.inr (Or.inl ⟨hf,hi⟩)
  · exact Or.inr (Or.inr ⟨hu,hj⟩)

structure Track (R : Room v d) (A H S O : Set R.α) (a q s b : ℕ) : Prop where
  ordinary : R.Pays A a
  markers : Stage R A H S q s
  outside : R.Pays O b
  cross : Apart O H (H ∪ A)

namespace Track

lemma step (h : Track R A H S O a q s b) (t : Final R A G a g) (sg : Apart S G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Track (R.prod K) (A ×ˢ U) (cover A H S (I ∪ J) W (X ∪ (Y ∪ Z)))
      (live A G S I J Z) (O ×ˢ W) (a*(36*k)) (gain k p a q s) (active k a g s) (b*(36*k)) :=
  ⟨h.ordinary.prod f.ordinary,h.markers.step t sg f hp,h.outside.prod f.outside,
    Stage.outside h.markers.sub h.cross f.vm⟩

lemma valid (h : Track R A H S O a q s b) : Mat.Valid v (.up a q b d) := by
  obtain ⟨M,m,order⟩ := h.markers.finish h.ordinary
  have u : Upper R A M O a q b :=
    ⟨h.ordinary,h.outside,order,
      h.cross.mono Set.Subset.rfl m (Set.union_subset_union m Set.Subset.rfl)⟩
  exact u.step

end Track

structure Prices where
  cost : ℕ
  a : ℕ
  q : ℕ
  s : ℕ
  b : ℕ
  g : ℕ

def Prices.mat (x : Prices) := Mat.up x.a x.q x.b x.cost

def Prices.add (k p d n : ℕ) (x : Prices) : Prices :=
  ⟨x.cost*d,x.a*(36*k),gain k p x.a x.q x.s,active k x.a x.g x.s,x.b*(36*k),n⟩

def Prices.two (k p d : ℕ) (x : Prices) :=
  Prices.add k p d (x.g*(50*k*k)) (Prices.add k p d (x.g*(7*k)) x)

def Run (v : Global T) (x : Prices) : Prop :=
  ∃ (R : Room v x.cost) (A H S O G : Set R.α),
    Track R A H S O x.a x.q x.s x.b ∧ Final R A G x.a x.g ∧ Apart S G A

variable {x : Prices}

lemma Run.valid (h : Run v x) : Mat.Valid v x.mat := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := h
  exact h.valid

lemma Run.last (h : Run v x) (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Mat.Valid v (x.add k p e 0).mat := by
  obtain ⟨_,_,_,_,_,_,h,t,sg⟩ := h
  exact (h.step t sg f hp).valid

lemma Run.two (h : Run v x) (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p)
    (g : Final K U F (36*k) (7*k)) (mf : Apart (I ∪ J) F U)
    {D : Set (K.α × K.α)} (t : Final (K.prod K) (U ×ˢ U) D (36*k*(36*k)) (50*k*k))
    (mt : Apart (live U F (I ∪ J) I J Z) D (U ×ˢ U)) :
    Run v (x.two k p e) := by
  obtain ⟨R,A,H,S,O,G,h,c,sg⟩ := h
  have r := (h.step c sg f hp).step (c.prod g) (guard sg mf) f hp
  have pair := c.pair t
  rw [← mul_assoc x.a] at pair
  exact ⟨_,_,_,_,_,_,r,pair,guardPair sg mt⟩

/-- The first position has no passive markers. -/
lemma Run.start {D : Set (R.α × K.α)}
    (h : R.Pays S (2*k)) (m : Apart S S A) (t : Final R A G (36*k) g) (sg : Apart S G A)
    (ho : R.Pays O b) (o : Apart O S (S ∪ A))
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p)
    (c : Final (R.prod K) (A ×ˢ U) D (36*k*(36*k)) n)
    (mt : Apart (live A G S I J Z) D (A ×ˢ U)) :
    Run v ((⟨d,36*k,2*k,2*k,b,g⟩ : Prices).add k p e n) := by
  have r : Track R A S S O (36*k) (2*k) (2*k) b := ⟨t.total,.start h m,ho,o⟩
  exact ⟨_,_,_,_,_,_,r.step t sg f hp,c,mt⟩

end Shannon.Five

/-!
## Reordering groups of active markers

In a split into two groups the internal order of either group is
irrelevant to mixed triples. In particular we can take a final part
of the first group, then keep that part and the whole second group.
-/

namespace Shannon.Five
open Tensor Stage

variable {T : Graph} {v : Global T} {d e f a b c g k p x y : ℕ}
  {R : Room v d} {K : Room v e}
  {A B C D G F H : Set R.α} {U I J W X Y Z : Set K.α}

structure Groups (R : Room v d) (A B : Set R.α) (a b : ℕ) : Prop where
  first : R.Pays A a
  last : R.Pays B b
  sep : Apart A (A ∪ B) B

namespace Groups

lemma joint (h : Groups R A B a b) : R.Pays (A ∪ B) (a+b) :=
  (Front.one h.first h.sep).before h.last

lemma restrict (h : Groups R A B a b) (hf : F ⊆ A) (hg : G ⊆ B)
    (pf : R.Pays F x) (pg : R.Pays G y) : Groups R F G x y :=
  ⟨pf,pg,h.sep.mono hf (Set.union_subset_union hf hg) hg⟩

lemma prod (h : Groups R A B a b) (px : K.Pays X x) (py : K.Pays Y y) :
    Groups (R.prod K) (A ×ˢ X) (B ×ˢ Y) (a*x) (b*y) :=
  ⟨h.first.prod px,h.last.prod py,h.sep.flip.l.flip.fst.left h.sep.flip.r.flip.fst⟩

lemma left (h : Groups R (A ∪ B) C (a+b) c) (g : Groups R A B a b) :
    Groups R A (B ∪ C) a (b+c) := by
  have s := h.sep.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have t := h.restrict Set.subset_union_right Set.Subset.rfl g.last h.last
  refine ⟨g.first,t.joint,?_⟩
  rw [← Set.union_assoc]
  exact (g.sep.left s.flip.l.r.flip.flip).mix s

lemma trim (h : Groups R A B a b) (t : Final R A F a f) :
    Final R (A ∪ B) (F ∪ B) (a+b) (f+b) := by
  obtain ⟨D,i,rfl,rfl,t⟩ := t
  have e := h.sep.flip.l.flip
  have s := e.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have m := s.flip.l.flip
  have q := h.restrict Set.subset_union_right Set.Subset.rfl t.back h.last
  refine ⟨D,i,Set.union_assoc _ _ _ |>.symm,(add_assoc _ _ _).symm,
    t.front.extra m, q.joint, ?_⟩
  exact t.sep.split s.flip.r.flip (h.sep.flip.r.flip.mono Set.subset_union_left
    Set.Subset.rfl Set.Subset.rfl)

lemma keep (h : Groups R A B a b) (t : Final R A F a f) : Groups R F B f b :=
  h.restrict t.sub Set.Subset.rfl t.last h.last

/-- If the first group already has the final factor Y, one can
cut the second group down to that same factor by ordering X first. -/
lemma equalize (h : Groups R A B a b) (t : Final K X Y x y) :
    Final (R.prod K) ((A ×ˢ Y) ∪ (B ×ˢ X)) ((A ∪ B) ×ˢ Y) (a*y+b*x) ((a+b)*y) := by
  obtain ⟨D,i,rfl,rfl,t⟩ := t
  have q : Front K D Y i := ⟨t.front,t.sep⟩
  refine ⟨_,_,?_,?_,(q.prepend (Y := A ∪ B) h.last).cut (h.joint.prod t.back)⟩
  · rw [Set.union_prod,Set.prod_union]
    exact Set.union_left_comm _ _ _
  · ring

end Groups

/-- Markers created at one position have two possible origins in the
old ordinary list, according to the choice of the new letter. -/
def fresh {α β : Type} (A G : Set α) (I J : Set β) := (G ×ˢ I) ∪ (A ×ˢ J)

lemma groups (f : Position K U I J W X Y Z k p)
    (c : Final R A G a g) (hs : R.Pays B b) (ss : Apart B B A) (sg : Apart B G A) :
    Groups (R.prod K) (B ×ˢ Z) (fresh A G I J) (b*(11*k)) (g*k+a*k) := by
  have ag := ss.mono Set.Subset.rfl Set.Subset.rfl c.sub
  have gg := sg.mono Set.Subset.rfl Set.Subset.rfl c.sub
  exact ⟨hs.prod f.late.back,(c.last.prod f.first).add (c.total.prod f.second) f.ii.snd f.ij.snd,
    (ag.fst.mix ss.fst).left (gg.fst.split sg.fst f.zj.l.snd)⟩

lemma Stage.pays {q} (h : Stage R A H B q b) : R.Pays B b := by
  obtain ⟨_,_,h,_⟩ := h
  exact h.pay

end Shannon.Five
