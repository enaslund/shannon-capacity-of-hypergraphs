module

public import F5AP.Weave

/-!
# A group beginning in position one or two

The possible second marks are the same in all groups. At a first
mark in position two there is one H before the mark. At a first
mark in position one, the whole second position is a band block.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined
open Tensor Seed

variable {α β : Type}

def startTerms (t : Path α) (X Y : Set β) (U L F : Set Head) :=
  (term t.second L Y ∪ term t.far F Y) ∪ term t.ordinary U X

variable {T : Graph} {v : Global T} {d e f k p u a b g i j l n : ℕ} (K : Lines v d k p)
  {S : Room v e} {t : Path S.α} {w : Count} (q : Pair v a b f)

lemma payStart (hw : Ways S t w) (hv : S.Pays t.ordinary n)
    {U L F : Set Head} (hu : (room2 K).Pays U i)
    (hl : (room2 K).Pays L j) (hf : (room2 K).Pays F l) :
    Has (S.prod ((room2 K).prod q.room)) (startTerms t q.X q.Y U L F)
      (n*(i*a)+w.bill (j*b) (l*b)) := by
  obtain ⟨D,h,o⟩ := hw
  have z := (o (hl.prod q.right) (hf.prod q.right)).shrink
    (Set.prod_mono Set.Subset.rfl (Set.subset_univ (U ×ˢ q.X)))
  have f := z.before (hv.prod (hu.prod q.left)) (q.sep.snd.snd.union q.sep.snd.snd)
  rw [add_comm]
  exact f.has.mono (Set.union_subset_union
    (Set.union_subset_union (Set.prod_mono (Set.Subset.trans Set.subset_union_left h.both)
      Set.Subset.rfl) (Set.prod_mono h.late Set.Subset.rfl)) Set.Subset.rfl)

inductive Opening
  | band (l : List ℕ)
  | mark (m : ℕ)

namespace Opening

def good : Opening → Bool
  | band l => Lines.good l
  | mark m => M.contains m

def box : Opening → Rect.Box
  | band l => (M,l)
  | mark m => (H++R,[m])

def terms (t : Path α) (X Y : Set β) : Opening → Set (α × Head × β)
  | band l => startTerms t X Y (panel changeList M l) (panel D.flatten M l) (panel D.flatten M l)
  | mark m => startTerms t X Y (panel changeList R [m]) (panel D.flatten H [m])
      (panel restD H [m] ∪ panel [96] R [m])

def one (k p g a b n : ℕ) (w : Count) :=
  n*((29*k+g)*(2*k)*a)+w.bill ((19*k+p)*(2*k)*b) ((19*k+p)*(2*k)*b)

def two (k p h g a b n : ℕ) (w : Count) :=
  n*((29*k+g)*(36*k)*a)+w.bill ((19*k+p)*h*b) (((18*k+p)*h+k*(36*k))*b)

def price (k p r s : ℕ) : Opening → ℕ
  | band l => (if l.length = 1 then k else p)*r
  | mark _ => k*s

lemma pay (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters))
    (hw : Ways S t w) (hv : S.Pays t.ordinary n) (o : Opening) (h : o.good = true) :
    Has (S.prod ((room2 K).prod q.room)) (o.terms t q.X q.Y)
      (o.price k p (one k p g a b n w) (two k p (priceH k p u) g a b n w)) := by
  have r := payChange K hg
  have d := D_pay K
  cases o with
  | band l =>
    have m := payM K
    have f := K.block (l := l) h
    have b := (d.prod m).prod f
    convert payStart K q hw hv ((r.prod m).prod f) b b using 1
    · rfl
    simp only [price,one,Count.bill]
    ring
  | mark j =>
    have s := he.payH K
    have m := payR K
    have f := (pay96 K s m).prod (atom K j)
    rw [Set.union_prod] at f
    convert payStart K q hw hv ((r.prod m).prod (atom K j)) ((d.prod s).prod (atom K j)) f using 1
    · rfl
    simp only [price,two,Count.bill]
    ring

end Opening
end Shannon.Five.Refined

/-!
## Comparisons for the opening groups

Use the two positions immediately following the pivot to compare
different groups. A pair of later endpoints instead uses the
exclusions on the tail, the old suffixes or the pivot itself.
-/

namespace Shannon.Five.Refined
open Tensor

variable {α β : Type} {x : Shape α} {t : Path α} {X Y : Set β}

def duo (q : α × Head × β) := (q.2.1.1.2,q.2.1.2)
def unmarked : Rect.Boxes := [(H++R,H++R)]

lemma later_duo : later x X Y ⊆ duo ⁻¹' Rect.set unmarked := by
  rw [unmarked,Rect.single,pts_append]
  rintro _ ((⟨_,⟨⟨_,h⟩,g⟩,_⟩|⟨_,⟨⟨_,h⟩,g⟩,_⟩)|(⟨_,⟨⟨_,h⟩,g⟩,_⟩|⟨_,⟨⟨_,h⟩,g⟩,_⟩))
  · exact ⟨Or.inl h,Or.inl g⟩
  all_goals exact ⟨Or.inr h,Or.inr g⟩

lemma Opening.sub (o : Opening) : o.terms t X Y ⊆ duo ⁻¹' Rect.box o.box := by
  cases o
  · rintro _ ((⟨_,h,_⟩|⟨_,h,_⟩)|⟨_,h,_⟩) <;> exact ⟨h.1.2,h.2⟩
  · simp only [Opening.box,Rect.box,pts_append]
    rintro _ ((⟨_,h,_⟩|⟨_,h|h,_⟩)|⟨_,h,_⟩)
    · exact ⟨Or.inl h.1.2,h.2⟩
    · exact ⟨Or.inl h.1.2,h.2⟩
    all_goals exact ⟨Or.inr h.1.2,h.2⟩

variable [AddCommMonoid α] [AddCommMonoid β]

lemma apart_duo {A B C : Set (Tri × Tri)} (e : Apart A B C) :
    Apart (duo (α := α) (β := β) ⁻¹' A) (duo ⁻¹' B) (duo ⁻¹' C) :=
  fun _ _ _ ha hb hc h => e ha hb hc (congrArg duo h)

lemma start_later (s : Separated x t) (q : Apart Y X X)
    (I J : List ℕ) (L F : Set Head) :
    Apart (startTerms t X Y (panel changeList I J) L F) (later x X Y) (later x X Y) := by
  let T := term x.double.both Set.univ Y
  let B := term x.single (panel joint R R) X
  let U := term x.plain (panel A R R) X
  have sub : later x X Y ⊆ T ∪ (B ∪ U) :=
    Set.union_subset_union (Set.union_subset
      (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))
      (Set.prod_mono Set.subset_union_right
        (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))) Set.Subset.rfl
  have e : Apart (term t.second Set.univ Y) (T ∪ (B ∪ U)) (T ∪ (B ∪ U)) :=
    s.dc.r.r.fst.split (s.dc.r.l.fst.mix s.dc.l.fst)
      (q.snd.snd.split q.snd.snd q.snd.snd)
  have sub' : term t.second L Y ∪ term t.far F Y ⊆ term t.second Set.univ Y :=
    Set.union_subset
      (Set.prod_mono Set.Subset.rfl (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))
      (Set.prod_mono s.sub (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))
  have c := s.vv.flip.r.flip
  have b := s.vv.flip.l.flip
  have f : Apart (pts changeList) (pts A) (pts A) := checked (by decide +kernel)
  have h : Apart (term t.ordinary (panel changeList I J) X) (T ∪ (B ∪ U)) (T ∪ (B ∪ U)) :=
    c.r.r.fst.split (c.r.l.fst.mix c.l.fst) (b.r.l.fst.split b.l.fst f.fst.fst.fst.snd)
  exact ((e.mono sub' Set.Subset.rfl Set.Subset.rfl).union h).mono Set.Subset.rfl sub sub

lemma Opening.apart (o : Opening) (s : Separated x t) (q : Apart Y X X) :
    Apart (o.terms t X Y) (later x X Y) (later x X Y) := by
  cases o <;> exact start_later s q _ _ _ _

end Shannon.Five.Refined

/-!
## The interleaving at the first two positions

In the cover we may forget the band at position two when position
one is marked. During the proof of the order we keep each block
of the band separate, including the block which is a line.
-/

namespace Shannon.Five.Refined
open Tensor Seed

variable {α β : Type} {x : Shape α} {t : Path α} {X Y : Set β}

def atOne (a : List ℕ) := (pts a ×ˢ pts M) ×ˢ anyLetter
def firstD := atOne D.flatten ∪ panel D.flatten H M
def firstS := atOne changeList ∪ panel changeList R M
def first96 := panel [96] R M

def earlier (t : Path α) (X Y : Set β) :=
  (term t.second firstD Y ∪ term t.far first96 Y) ∪ term t.ordinary firstS X

lemma Opening.inside (o : Opening) (h : o.good = true) (hs : t.far ⊆ t.second) :
    o.terms t X Y ⊆ earlier t X Y := by
  cases o with
  | band l =>
    have s (a) : panel a M l ⊆ atOne a := Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
    have w := (s D.flatten).trans (Set.subset_union_left (t := panel D.flatten H M))
    exact Set.union_subset_union
      ((Set.union_subset (Set.prod_mono Set.Subset.rfl (Set.prod_mono w Set.Subset.rfl))
        (Set.prod_mono hs (Set.prod_mono w Set.Subset.rfl))).trans Set.subset_union_left)
      (Set.prod_mono Set.Subset.rfl (Set.prod_mono ((s _).trans Set.subset_union_left) Set.Subset.rfl))
  | mark m =>
    have hm : pts [m] ⊆ pts M := by
      have hh : m ∈ M := by simpa [good] using h
      rintro z ⟨i,hi,rfl⟩
      obtain rfl := List.mem_singleton.mp hi
      exact ⟨_,hh,rfl⟩
    have j : panel D.flatten H [m] ⊆ firstD :=
      (Set.prod_mono Set.Subset.rfl hm).trans Set.subset_union_right
    have g : panel restD H [m] ⊆ firstD :=
      (Set.prod_mono (Set.prod_mono restD_sub Set.Subset.rfl) Set.Subset.rfl).trans j
    rintro z ((⟨h,u,v⟩|⟨h,u|u,v⟩)|⟨h,u,v⟩)
    · exact Or.inl (Or.inl ⟨h,j u,v⟩)
    · exact Or.inl (Or.inl ⟨hs h,g u,v⟩)
    · exact Or.inl (Or.inr ⟨h,⟨u.1,hm u.2⟩,v⟩)
    · exact Or.inr ⟨h,Or.inr ⟨u.1,hm u.2⟩,v⟩

namespace Opening

def verify : List Opening → Bool
  | [] => true
  | o::l => o.good && Rect.excludes [o.box] (o.box::l.map box) (l.map box ++ unmarked) &&
      verify l

def cost (k p r s : ℕ) (l : List Opening) := (l.map (price k p r s)).sum

def stack (t : Path α) (X Y : Set β) (l : List Opening) :=
  {z | ∃ o ∈ l, z ∈ o.terms t X Y}

lemma stack_sub (l : List Opening) :
    stack t X Y l ⊆ duo ⁻¹' Rect.set (l.map box) := by
  rintro z ⟨o,ho,h⟩
  induction l with
  | nil => contradiction
  | cons w l ih =>
    rw [List.map_cons,Rect.cons,Set.preimage_union]
    rcases List.mem_cons.mp ho with rfl|ho
    · exact Or.inl (o.sub h)
    · exact Or.inr (ih ho)

lemma stack_inside (l : List Opening) (h : verify l = true) (hs : t.far ⊆ t.second) :
    stack t X Y l ⊆ earlier t X Y := by
  rintro z ⟨o,ho,e⟩
  exact o.inside (by
    induction l with
    | nil => contradiction
    | cons w l ih =>
      simp only [verify,Bool.and_eq_true] at h
      rcases List.mem_cons.mp ho with rfl|ho
      · exact h.1.1
      · exact ih h.2 ho) hs e

end Opening
end Shannon.Five.Refined

/-!
## First row of the refined matrix

The two sums over the opening groups contribute 33 points and
one line to the first group, two points to the second group.
We separate the coefficient of the eight-point price from the
double-mark count.
-/

namespace Shannon.Five.Refined
open Tensor Seed

variable {T : Graph} {v : Global T} {d e f k p u a b g j r s : ℕ} (K : Lines v d k p)
  {S : Room v e} {t : Path S.α} {x : Shape S.α} {z : Bill} (q : Pair v a b f)

namespace Opening

lemma assemble (l : List Opening) (h : verify l = true) (sep : Separated x t)
    (pay : ∀ o : Opening, o.good = true →
      Has (S.prod ((room2 K).prod q.room)) (o.terms t q.X q.Y) (o.price k p r s))
    (old : Has (S.prod ((room2 K).prod q.room)) (later x q.X q.Y) j) :
    Has (S.prod ((room2 K).prod q.room)) (stack t q.X q.Y l ∪ later x q.X q.Y)
      (cost k p r s l+j) := by
  induction l with
  | nil => simpa [stack,cost] using old
  | cons o l ih =>
    simp only [verify,Bool.and_eq_true] at h
    have e := Rect.apart h.1.2
    rw [Rect.cons,Rect.nil,Set.union_empty,Rect.cons,Rect.append] at e
    have m := apart_duo (α := S.α) (β := q.room.α) e
    rw [Set.preimage_union,Set.preimage_union] at m
    have hl := stack_sub (t := t) (X := q.X) (Y := q.Y) l
    have w := Set.union_subset_union hl (later_duo (x := x) (X := q.X) (Y := q.Y))
    have ho := o.sub (t := t) (X := q.X) (Y := q.Y)
    have a := m.mono ho (Set.union_subset_union ho hl) w
    have d := (pay o h.1.1).add (ih h.2) a.flip.l.flip
      (a.flip.r.flip.l.split a.flip.r.flip.r (o.apart sep q.sep))
    rw [show stack t q.X q.Y (o::l) = o.terms t q.X q.Y ∪ stack t q.X q.Y l by
      ext; simp [stack],Set.union_assoc,cost,List.map_cons,List.sum_cons,add_assoc]
    exact d

def opening : List Opening :=
  [.band [118],.band [43],.band [37],.band [72],.band [21],.band [48],.band [65],
   .band [15],.band [73],.band [76],.band [19],.band [44],.band [117],.band [86],
   .band [93],.band [112],.band [95],.band [31],.band [81],.band [10],.band [90],
   .band [114],.band [69],.band [57],.band [58],.band [12],.mark 53,
   .band [32],.band [8],.band [80],.band [45],.mark 2,
   .band [24,47,70,98],.band [83],.band [6],.band [22]]

set_option maxHeartbeats 2500000 in
lemma verified : verify opening = true := by decide +kernel

lemma counts (l : List Opening) : cost k p r s l =
    (cost 1 0 1 0 l*k+cost 0 1 1 0 l*p)*r+cost 1 1 0 1 l*k*s := by
  induction l with
  | nil => simp [cost]
  | cons o l ih =>
    have c (k p r s : ℕ) : cost k p r s (o::l) = o.price k p r s+cost k p r s l := rfl
    simp only [c,ih]
    cases o with
    | band u => by_cases he : u.length = 1 <;> simp [price,he] <;> ring
    | mark => simp [price]; ring

lemma amount (k p r s : ℕ) : cost k p r s opening = (33*k+p)*r+2*k*s := by
  rw [counts, show cost 1 0 1 0 opening = 33 by decide +kernel,
    show cost 0 1 1 0 opening = 1 by decide +kernel,
    show cost 1 1 0 1 opening = 2 by decide +kernel,one_mul]

end Opening

def Bill.marks (k p : ℕ) (z : Bill) :=
  z.row.marks k+((33*k+p)*(2*k)+2*k*(36*k))*z.row.ordinary

def Bill.pairs (k p h : ℕ) (z : Bill) :=
  z.row.pairs k p h+(33*k+p)*z.ways.bill ((19*k+p)*(2*k)) ((19*k+p)*(2*k))+
    2*k*z.ways.bill ((19*k+p)*h) ((18*k+p)*h+k*(36*k))

def Bill.left (k p g : ℕ) (z : Bill) := z.row.final k p+z.marks k p*(29*k+g)

lemma first (he : Eleven K u) (hg : g*K.unit ≤ val v (pts Eight.letters))
    (hw : Ways S t z.ways) (h : Interval S x t z.row) :
    Has (S.prod ((room2 K).prod q.room)) (earlier t q.X q.Y ∪ later x q.X q.Y)
      (z.left k p g*a+z.pairs k p (priceH k p u)*b) := by
  have a := Opening.assemble K q _ Opening.verified h.sep
    (Opening.pay K q he hg hw h.save.cut.total) (payLater K q he hg h)
  rw [Opening.amount] at a
  have s := Opening.stack_inside _ Opening.verified h.sep.sub (X := q.X) (Y := q.Y)
  convert a.mono (Set.union_subset_union s Set.Subset.rfl) using 1
  simp only [Bill.left,Bill.marks,Bill.pairs,Opening.one,Opening.two,Count.bill]
  ring

end Shannon.Five.Refined
