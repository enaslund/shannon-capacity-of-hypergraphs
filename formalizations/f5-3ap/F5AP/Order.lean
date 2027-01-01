module

public import F5AP.Field

/-!
# Ordered pieces with a reserved tail

`Order R A B a` gives the price of A, with an extra condition on its
order. If the midpoint and one endpoint are in A, in that order,
the other endpoint cannot be in B. There is no condition on two
endpoints in B. This distinction will allow a return pass.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

namespace Apart

variable {α : Type} [AddCommMonoid α] {A B C D : Set α}

lemma left (h : Apart A B C) (i : Apart A D C) : Apart A (B ∪ D) C :=
  (h.flip.mix i.flip).flip

lemma l (h : Apart A B (C ∪ D)) : Apart A B C :=
  h.mono Set.Subset.rfl Set.Subset.rfl Set.subset_union_left

lemma r (h : Apart A B (C ∪ D)) : Apart A B D :=
  h.mono Set.Subset.rfl Set.Subset.rfl Set.subset_union_right

lemma empty : Apart (∅ : Set α) B C := fun _ _ _ h => False.elim h

lemma void : Apart A B (∅ : Set α) := fun _ _ _ _ _ h => False.elim h

end Apart

variable {T : Graph} {V : Global T} {d e a b c f x y : ℕ}
  {R : Room V d} {S : Room V e} {A B C D : Set R.α} {X Y : Set S.α}

lemma Room.empty (R : Room V d) : R.Pays ∅ 0 := by constructor <;> simp

inductive Order (R : Room V d) : Set R.α → Set R.α → ℕ → Prop
  | one {A B : Set R.α} {a : ℕ} (ha : R.Pays A a) (h : Apart A A B) : Order R A B a
  | cons {A B C : Set R.α} {a b : ℕ} (ha : Order R A (B ∪ C) a) (hb : Order R B C b)
      (h : Apart A B (B ∪ C)) : Order R (A ∪ B) C (a+b)

namespace Order

lemma shrink (h : Order R A B a) (h' : C ⊆ B) : Order R A C a := by
  induction h generalizing C with
  | one ha h => exact one ha (h.mono Set.Subset.rfl Set.Subset.rfl h')
  | @cons _ U _ _ _ _ _ hs ih ik =>
    have ht := Set.union_subset_union (Set.Subset.refl U) h'
    exact cons (ih ht) (ik h') (hs.mono Set.Subset.rfl Set.Subset.rfl ht)

lemma extra (h : Order R A B a) (h' : Apart A A C) : Order R A (B ∪ C) a := by
  induction h with
  | one ha hs => exact one ha (hs.mix h')
  | @cons A B D a b _ _ hs ih ik =>
    have h₁ := h'.mono Set.subset_union_left Set.subset_union_left Set.Subset.rfl
    have h₂ := h'.mono Set.subset_union_right Set.subset_union_right Set.Subset.rfl
    have h₃ := h'.mono Set.subset_union_left Set.subset_union_right Set.Subset.rfl
    exact cons (by rw [← Set.union_assoc]; exact ih h₁) (ik h₂) (hs.l.mix (hs.r.mix h₃))

lemma before (h : Order R A B a) (hb : R.Pays B b) (h' : Apart A B B) :
    R.Pays (A ∪ B) (a+b) := by
  induction h generalizing b with
  | one ha hs => exact ha.add hb hs h'
  | cons _ _ hs ih ik =>
    rw [Set.union_assoc, add_assoc]
    exact ih (ik hb (h'.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl))
      (hs.l.split hs.r (h'.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl))

lemma pays (h : Order R A B a) : R.Pays A a := by
  simpa using (h.shrink (Set.empty_subset _)).before R.empty Apart.void

lemma prod (h : Order R A B a) (hx : S.Pays X x) :
    Order (R.prod S) (A ×ˢ X) (B ×ˢ Y) (a*x) := by
  induction h generalizing Y with
  | one ha hs => exact one (ha.prod hx) hs.fst
  | @cons A B C a b _ _ hs ih ik =>
    rw [Set.union_prod, add_mul]
    exact cons ((ih (Y := Set.univ)).shrink (Set.union_subset
      (Set.prod_mono Set.subset_union_left (Set.subset_univ X))
      (Set.prod_mono Set.subset_union_right (Set.subset_univ Y)))) ik (hs.l.fst.mix hs.r.fst)

lemma prepend (h : Order R A B a) (hx : S.Pays X x) :
    Order (S.prod R) (X ×ˢ A) (Y ×ˢ B) (x*a) := by
  induction h generalizing Y with
  | one ha hs => exact one (hx.prod ha) hs.snd
  | @cons A B C a b _ _ hs ih ik =>
    rw [Set.prod_union, mul_add]
    exact cons ((ih (Y := Set.univ)).shrink (Set.union_subset
      (Set.prod_mono (Set.subset_univ X) Set.subset_union_left)
      (Set.prod_mono (Set.subset_univ Y) Set.subset_union_right))) ik (hs.l.snd.mix hs.r.snd)

lemma markers (h : Order R A B a) (hb : R.Pays B b) : Markers R A B a b := by
  intro k x y P
  rw [add_comm]
  exact (h.prod P.right).before (hb.prod P.left) P.sep.snd

end Order

lemma Change.order {f : S.α → R.α} (h : Change S R f) (p : Order R A B a) : Order S (f ⁻¹' A) (f ⁻¹' B) a := by
  induction p with
  | one h₁ h₂ => exact .one (h.pay h₁) (h.separate h₂)
  | cons _ _ e ih ik =>
    rw [Set.preimage_union]
    exact .cons ih ik (h.separate e)

lemma Scale.order {s : F → Bool} {l t} (K : Scale V s d a)
    (hs : fits s l = true) (hp : peel [] t l = true) :
    Order K.room (pts l) (pts t) (l.length*a) := by
  induction l with
  | nil => simp only [pts_nil, List.length_nil, zero_mul]; exact .one K.room.empty Apart.empty
  | cons i l ih =>
    rw [peel, Bool.and_eq_true] at hp
    have tail : fits s l = true := by
      simp only [fits, List.all_cons, Bool.and_eq_true] at hs
      exact hs.2
    have h := checked hp.1
    simp only [List.append_nil, pts_cons, pts_nil, Set.union_empty, pts_append l t] at h
    rw [pts_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact .cons (.one (K.point hs (by simp)) (h.mono Set.Subset.rfl Set.subset_union_left
      Set.Subset.rfl)) (ih tail hp.2) (h.mono Set.Subset.rfl Set.subset_union_right Set.Subset.rfl)

namespace Scale

variable {s : F → Bool} {m n k : ℕ} (K : Scale V s d k)

lemma list {l} (hs : fits s l = true) (hp : peel [] [] l = true) :
    K.room.Pays (pts l) (l.length*k) :=
  (K.order hs hp).pays

lemma markersOfList {l t} (ht : K.room.Pays (pts t) n)
    (hs : fits s l = true) (hp : peel [] t l = true) :
    Markers K.room (pts l) (pts t) (l.length*k) n :=
  (K.order hs hp).markers ht

lemma upper {u w l} (hu : K.room.Pays (pts u) m) (hw : K.room.Pays (pts w) n)
    (hs : fits s l = true) (hp : peel [] u l = true)
    (he : check w l (l++u) = true) :
    Upper K.room (pts u) (pts l) (pts w) m (l.length*k) n := by
  refine ⟨hu, hw, K.markersOfList hu hs hp, ?_⟩
  rw [← pts_append]
  exact checked he

end Scale

end Shannon.Five

/-!
## Permuting factors in product lists
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e k u n l x y a b : ℕ}
  {R : Room v d} {S : Room v e} {P : Room v k}

variable {U M W : Set R.α} {A B C : Set S.α} {c : ℕ}

/-- Put the new mark before the old ones. -/
lemma Upper.prepend (h : Upper R U M W u n l) (g : Upper S A B C a b c) :
    Upper (R.prod S) (U ×ˢ A) ((M ×ˢ C) ∪ (U ×ˢ B)) (W ×ˢ C) (u*a) (n*c+u*b) (l*c) := by
  refine ⟨h.ordinary.prod g.ordinary, h.outside.prod g.outside, ?_, ?_⟩
  · intro i x y q
    rw [show u*a*x+(n*c+u*b)*y = u*(a*x+b*y)+n*(c*y) by ring]
    convert (h.order (g.push q)).regroup using 1
    ext x
    change _ ↔ (x.1.1 ∈ M ∧ x.1.2 ∈ C ∧ x.2 ∈ q.Y) ∨
      x.1.1 ∈ U ∧ ((x.1.2 ∈ B ∧ x.2 ∈ q.Y) ∨ (x.1.2 ∈ A ∧ x.2 ∈ q.X))
    simp only [Set.mem_union, Set.mem_prod]
    tauto
  · exact ((h.cross.l.fst.mix h.cross.r.fst).mix h.cross.r.fst).left
      ((h.cross.r.flip.fst.mix g.cross.l.snd).mix g.cross.r.snd)

end Shannon.Five

/-!
## Splitting ordered lists

We reserve an ordinary set U after the list of markers. When a marker
is the midpoint, two ordinary endpoints will be handled by the old
suffixes. At a cut between two pieces of the marker list, one still has
to handle a later marker together with an ordinary endpoint.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e a b c x y : ℕ}
  {R : Room v d} {S : Room v e} {A B C U : Set R.α} {X Y : Set S.α}

structure Lead (R : Room v d) (A B U : Set R.α) (a : ℕ) : Prop where
  ord : Order R A (B ∪ U) a
  sep : Apart A B (B ∪ U)

namespace Lead

lemma shrink (h : Lead R A B U a) (hc : C ⊆ B) : Lead R A C U a :=
  ⟨h.ord.shrink (Set.union_subset_union hc Set.Subset.rfl),
   h.sep.mono Set.Subset.rfl hc (Set.union_subset_union hc Set.Subset.rfl)⟩

lemma cons (h : Lead R A (B ∪ C) U a) (k : Lead R B C U b) :
    Lead R (A ∪ B) C U (a+b) := by
  have ho := h.ord
  have hs := h.sep
  rw [Set.union_assoc] at ho hs
  exact ⟨.cons ho k.ord hs.flip.l.flip, hs.r.flip.r.flip.union k.sep⟩

lemma close (h : Lead R A B U a) (k : Order R B U b) : Order R (A ∪ B) U (a+b) :=
  .cons h.ord k h.sep

/-- Append the ordinary outside list at every passive marker. -/
lemma passive {Z Q : Set S.α} (h : Lead R A B U a) (hx : S.Pays X x)
    (ex : Apart X Y (Y ∪ Z)) :
    Lead (R.prod S) (A ×ˢ X) ((B ×ˢ Q) ∪ (U ×ˢ Y)) (U ×ˢ Z) (a*x) := by
  refine ⟨(h.ord.prod (Y := Set.univ) hx).shrink ?_, ?_⟩
  · rintro _ ((⟨hb,_⟩|⟨hu,_⟩)|⟨hu,_⟩)
    · exact ⟨Or.inl hb,trivial⟩
    · exact ⟨Or.inr hu,trivial⟩
    · exact ⟨Or.inr hu,trivial⟩
  · exact ((h.sep.l.fst.mix h.sep.r.fst).mix h.sep.r.fst).left
      ((h.sep.r.flip.fst.mix ex.l.snd).mix ex.r.snd)

end Lead

/-- Split an ordered list into an initial and a final piece. -/
structure Cut (R : Room v d) (A B : Set R.α) (a b : ℕ) : Prop where
  front : Order R A B a
  back : R.Pays B b
  sep : Apart A B B

namespace Cut

lemma pays (h : Cut R A B a b) : R.Pays (A ∪ B) (a+b) := h.front.before h.back h.sep

lemma prod (h : Cut R A B a b) (g : Cut S X Y x y) :
    Cut (R.prod S) (((A ∪ B) ×ˢ (X ∪ Y)) \ (B ×ˢ Y)) (B ×ˢ Y)
      (a*(x+y)+b*x) (b*y) := by
  have ab : Disjoint A B := Set.disjoint_left.mpr fun z i j => h.sep i j j rfl
  have xy : Disjoint X Y := Set.disjoint_left.mpr fun z i j => g.sep i j j rfl
  rw [show (A ∪ B) ×ˢ (X ∪ Y) \ (B ×ˢ Y) = A ×ˢ (X ∪ Y) ∪ B ×ˢ X by
    ext; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_prod]
    grind]
  refine ⟨.cons ?_ (g.front.prepend h.back) (h.sep.fst.mix h.sep.fst),
    h.back.prod g.back, h.sep.fst.union g.sep.snd⟩
  rw [← Set.prod_union]
  exact h.front.prod g.pays

/-- Insert a band before the remaining bands and the new markers.
The marks over G may be put later using the old exclusion alone. -/
lemma band {G : Set R.α} {J M F : Set S.α} (h : Cut S X Y x y)
    (ha : R.Pays A a) (hs : Apart A A U) (hg : G ⊆ U) (hsg : Apart A G U)
    (hj : Apart X M (M ∪ F)) :
    Lead (R.prod S) (A ×ˢ X) ((A ×ˢ Y) ∪ ((G ×ˢ J) ∪ (U ×ˢ M))) (U ×ˢ F) (a*x) := by
  have gg := hsg.mono Set.Subset.rfl Set.Subset.rfl hg
  have ag := hs.mono Set.Subset.rfl Set.Subset.rfl hg
  refine ⟨?_, ?_⟩
  · rw [Set.union_assoc (A ×ˢ Y)]
    exact (h.front.prepend ha).extra ((ag.fst.mix hs.fst).mix hs.fst)
  · exact ((h.sep.snd.mix (ag.fst.mix hs.fst)).mix hs.fst).left
      (((ag.flip.fst.mix (gg.fst.mix hsg.fst)).mix hsg.fst).left
        ((hs.flip.fst.mix (hsg.flip.fst.mix hj.l.snd)).mix hj.r.snd))

end Cut

end Shannon.Five

/-!
## Ordered blocks of points and punctured lines

The four entries of a line are numbered by the nonzero letters. We check
the implication on progressions needed to charge the line price. A list
of blocks can be verified with a prescribed set of letters still to come.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e k p a b c : ℕ}
  {R : Room v d} {S : Room v e} {A B C : Set R.α}

/-- A prefix of an ordered list, leaving B. -/
structure Front (R : Room v d) (A B : Set R.α) (a : ℕ) : Prop where
  ord : Order R A B a
  sep : Apart A B B

namespace Front

lemma nil : Front R ∅ B 0 := ⟨.one R.empty .empty,.empty⟩

lemma one (ha : R.Pays A a) (h : Apart A (A ∪ B) B) : Front R A B a :=
  ⟨.one ha h.flip.l.flip,h.flip.r.flip⟩

lemma shrink (h : Front R A B a) (s : C ⊆ B) : Front R A C a :=
  ⟨h.ord.shrink s,h.sep.mono Set.Subset.rfl s s⟩

lemma cons (h : Front R A (B ∪ C) a) (g : Front R B C b) : Front R (A ∪ B) C (a+b) :=
  ⟨.cons h.ord g.ord h.sep.flip.l.flip, h.sep.r.flip.r.flip.union g.sep⟩

lemma cut (h : Front R A B a) (g : R.Pays B b) : Cut R A B a b := ⟨h.ord,g,h.sep⟩

lemma before (h : Front R A B a) (g : R.Pays B b) : R.Pays (A ∪ B) (a+b) :=
  h.ord.before g h.sep

lemma prod {X Y : Set S.α} (h : Front R A B a) (hx : S.Pays X b) :
    Front (R.prod S) (A ×ˢ X) (B ×ˢ Y) (a*b) := ⟨h.ord.prod hx,h.sep.fst⟩

lemma prepend {X Y : Set S.α} (h : Front R A B a) (hx : S.Pays X b) :
    Front (S.prod R) (X ×ˢ A) (Y ×ˢ B) (b*a) := ⟨h.ord.prepend hx,h.sep.snd⟩

end Front

namespace Scale

variable {s : F → Bool}

lemma frontFits (K : Scale v s d k) {l t} (hs : fits s l = true) (h : peel t [] l = true) :
    Front K.room (pts l) (pts t) (l.length*k) := by
  induction l with
  | nil => simpa using (Front.nil (R := K.room) (B := pts t))
  | cons i l ih =>
    rw [peel, Bool.and_eq_true] at h
    have tail : fits s l = true := by
      simp only [fits, List.all_cons, Bool.and_eq_true] at hs
      exact hs.2
    have e := checked h.1
    simp only [List.append_nil, List.cons_append, pts_cons, pts_append,pts_nil,Set.union_empty] at e
    rw [pts_cons, List.length_cons, Nat.succ_mul, add_comm]
    exact (Front.one (K.point hs (by simp)) e).cons (ih tail h.2)

lemma pref (K : Scale v s d k) {l t} {n : ℕ} (ht : K.room.Pays (pts t) n)
    (hs : fits s l = true) (hp : peel t [] l = true) :
    K.room.Pays (pts (l ++ t)) (l.length*k+n) := by
  rw [pts_append]
  exact (K.frontFits hs hp).before ht

variable (K : Scale v full d k)

lemma sub (l : List ℕ) : pts l ⊆ K.room.space := by
  rintro _ _
  exact ⟨rfl,rfl,rfl⟩

lemma plain (l : List ℕ) (h : peel [] [] l = true) : K.room.Pays (pts l) (l.length*k) :=
  K.list (by simp [fits,full]) h

lemma front {l t} (h : peel t [] l = true) :
    Front K.room (pts l) (pts t) (l.length*k) :=
  K.frontFits (by simp [fits,full]) h

end Scale

/-- Prices of the two elementary kinds of blocks. -/
structure Lines (v : Global T) (d k p : ℕ) extends Scale v full d k where
  line : p * unit ≤ val v (digits nz)

namespace Lines

abbrev room (K : Lines v d k p) := K.toScale.room

def atDigit (l : List ℕ) (x : F) : Tri :=
  if x = 0 then pt l[0]! + pt l[0]! - pt l[1]! else pt l[x.val-1]!

def good (l : List ℕ) : Bool :=
  l.length == 1 || (l.length == 4 &&
    decide (∀ x : F, nz x = true → l.any (fun i => pt i == atDigit l x) = true) &&
    decide (∀ x y z : F, atDigit l x + atDigit l z = atDigit l y + atDigit l y → x+z=y+y))

def chain (t : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | l::r => good l && check l (l ++ (r.flatten ++ t)) (r.flatten ++ t) && chain t r

def singles (l : List (List ℕ)) := (l.filter (fun x => x.length == 1)).length
def lines (l : List (List ℕ)) := (l.filter (fun x => x.length != 1)).length

variable (K : Lines v d k p)

lemma block {l : List ℕ} (h : good l = true) :
    K.room.Pays (pts l) (if l.length = 1 then k else p) := by
  refine ⟨K.toScale.sub _, ?_⟩
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split
  · rename_i he
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp he
    exact K.one.trans (one_le_val v (x := pt i) ⟨i,by simp,rfl⟩)
  · rename_i he
    obtain ⟨⟨_,hg⟩,hf⟩ := h.resolve_left he
    exact K.line.trans (val_map v (atDigit l)
      (by simpa [digits, pts, List.any_eq_true] using hg) hf)

lemma prefixAux {t L} (h : chain t L = true) :
    Front K.room (pts L.flatten) (pts t) (singles L*k+lines L*p) := by
  induction L with
  | nil => simp only [singles,lines,List.filter_nil,List.length_nil,zero_mul,zero_add,
      List.flatten_nil,pts_nil]; exact .nil
  | cons l r ih =>
    simp only [chain, Bool.and_eq_true] at h
    have f := checked h.1.2
    rw [pts_append,pts_append] at f
    have g := (Front.one (K.block h.1.1) f).cons (ih h.2)
    rw [List.flatten_cons,pts_append]
    convert g using 1
    by_cases hl : l.length = 1 <;> simp [singles, lines,hl] <;> ring

lemma front (L : List (List ℕ)) (i j : ℕ) {t}
    (h : chain t L = true ∧ singles L = i ∧ lines L = j) :
    Front K.room (pts L.flatten) (pts t) (i*k+j*p) := by
  rw [← h.2.1,← h.2.2]
  exact K.prefixAux h.1

lemma pay (L : List (List ℕ)) (i j : ℕ)
    (h : chain [] L = true ∧ singles L = i ∧ lines L = j) :
    K.room.Pays (pts L.flatten) (i*k+j*p) :=
  (K.front L i j h).ord.pays

end Lines
end Shannon.Five
