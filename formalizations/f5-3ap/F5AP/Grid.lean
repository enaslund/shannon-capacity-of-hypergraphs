module

public import F5AP.Order

/-!
# Orders in a product of two three-digit alphabets

A tile fixes the second letter and uses a list of possible first letters.
Pack a whole grid into one natural number, with 125 bits for each fixed
letter. For each possible midpoint the two small neighbourhood lists give
all endpoint pairs to check, independently of the area of the grid.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five

namespace Grid
open Tensor

abbrev Tile := List ℕ × ℕ
abbrev Plan := List Tile

def slab (t : Tile) : Set (Tri × Tri) := pts t.1 ×ˢ {pt t.2}

def area : Plan → Set (Tri × Tri)
  | [] => ∅
  | t::l => slab t ∪ area l

def rect (u v : List ℕ) : Plan := v.map fun j => (u,j)
def cells (l : List ℕ) : Plan := l.map fun i => ([i/125],i%125)

@[simp] lemma area_append (l t) : area (l ++ t) = area l ∪ area t := by
  induction l <;> simp [area, *,Set.union_assoc]

@[simp] lemma area_rect (u v) : area (rect u v) = pts u ×ˢ pts v := by
  induction v with
  | nil => simp [rect,area]
  | cons i l ih =>
    change slab (u,i) ∪ area (rect u l) = _
    rw [ih,pts_cons,Set.prod_union]
    rfl

def mark (t : Tile) := mask t.1 <<< (125 * num (pt t.2))

def board : Plan → ℕ
  | [] => 0
  | t::l => mark t ||| board l

def index (x : Tri × Tri) := 125 * num x.2 + num x.1

lemma mark_mem (t : Tile) (x : Tri × Tri) :
    (mark t).testBit (index x) = true ↔ x ∈ slab t := by
  rw [mark,Nat.testBit_shiftLeft,index]
  by_cases h : x.2 = pt t.2
  · rw [h]
    simp [slab,h,test_mask]
  have hne : num x.2 ≠ num (pt t.2) := fun he => h (num_inj he)
  simp [slab,h,mask_mem]
  have := num_lt x.1
  intros
  have := num_lt (pt t.2)
  grind [num_lt]

lemma mem (l) (x : Tri × Tri) : (board l).testBit (index x) = true ↔ x ∈ area l := by
  induction l <;> simp [area, board, mark_mem, *]

lemma equate {l r} (h : board l = board r) : area l = area r := by
  ext; rw [← mem,h, mem]

lemma subset {l r} (h : board l ||| board r = board r) : area l ⊆ area r := by
  intro x hx
  rw [← mem,← h,Nat.testBit_or,(mem l _).mpr hx]; rfl

/-- Possible endpoint pairs in one factor. -/
def adj (u : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  let s := mask u
  u.filterMap fun j =>
    let m := num (pt i + pt i - pt j)
    if s.testBit m then some (num (pt j),m) else none

lemma covered {u : List ℕ} {i x z} (hx : x ∈ pts u) (hz : z ∈ pts u)
    (he : x+z = pt i + pt i) : (num x,num z) ∈ adj u i := by
  obtain ⟨j,hj,rfl⟩ := hx
  exact List.mem_filterMap.mpr ⟨j,hj,by
    simp [← he, add_sub_cancel_left, (test_mask u _).mpr hz]⟩

def allowed (u v : List ℕ) (b : Tile) (tail : ℕ) : Bool :=
  let total := mark b ||| tail
  let cols := adj v b.2
  b.1.all fun i => (adj u i).all fun r => cols.all fun c =>
    !(total.testBit (125*c.1 + r.1) && tail.testBit (125*c.2 + r.2))

lemma isolated {u v b l} (hs : area (b::l) ⊆ pts u ×ˢ pts v)
    (h : allowed u v b (board l) = true) : Apart (slab b) (slab b ∪ area l) (area l) := by
  rintro ⟨y,a⟩ x z ⟨⟨i,hi,hiy⟩,ha⟩ hx hz he
  change pt i = y at hiy
  change a = pt b.2 at ha
  subst y a
  have xx := hs hx
  have zz := hs (Or.inr hz)
  have h₁ := covered xx.1 zz.1 (congrArg Prod.fst he)
  have h₂ := covered xx.2 zz.2 (congrArg Prod.snd he)
  simp only [allowed,List.all_eq_true] at h
  have bad : !((board (b::l)).testBit (index x) && (board l).testBit (index z)) = true :=
    h i hi _ h₁ _ h₂
  rw [(mem (b::l) x).mpr hx, (mem _ z).mpr hz] at bad
  contradiction

def check (u v : List ℕ) (z : ℕ) : Plan → Bool
  | [] => true
  | b::l => Lines.good b.1 && allowed u v b (board l ||| z) && check u v z l

lemma board_append (l t) : board (l ++ t) = board l ||| board t := by
  induction l <;> simp [board, *,Nat.or_assoc]

variable {T : Graph} {v : Global T} {d k p : ℕ}
  (K : Lines v d k p)

lemma order {u w l t} (h : check u w (board t) l = true) (hs : area (l++t) ⊆ pts u ×ˢ pts w) :
    Front (K.room.prod K.room) (area l) (area t)
      ((Lines.singles (l.map Prod.fst)*k + Lines.lines (l.map Prod.fst)*p)*k) := by
  induction l with
  | nil => simp [Lines.singles, Lines.lines, area]; exact Front.nil
  | cons b l ih =>
    simp only [check,Bool.and_eq_true] at h
    have e := isolated (l := l++t) hs (by rw [board_append]; exact h.1.2)
    rw [area_append] at e
    have hp := (K.block h.1.1).prod
      (K.toScale.point (i := b.2) (l := [b.2]) (by simp [fits,full]) (by simp))
    have g := (Front.one hp e).cons (ih h.2 (Set.Subset.trans Set.subset_union_right hs))
    rw [area]
    convert g using 1 <;> try rfl
    by_cases hl : b.1.length = 1 <;> simp [Lines.singles, Lines.lines,hl] <;> ring

def certify (u w : List ℕ) (l t : Plan) (i j : ℕ) : Prop :=
  check u w (board t) l = true ∧ board (l++t) ||| board (rect u w) = board (rect u w) ∧
    Lines.singles (l.map Prod.fst) = i ∧ Lines.lines (l.map Prod.fst) = j

instance (u w l t i j) : Decidable (certify u w l t i j) := by unfold certify; infer_instance

lemma front (u w : List ℕ) (l t : Plan) (i j : ℕ) (h : certify u w l t i j) :
    Front (K.room.prod K.room) (area l) (area t) ((i*k+j*p)*k) := by
  rw [← h.2.2.1,← h.2.2.2]
  exact order K h.1 (by rw [← area_rect]; exact subset h.2.1)

end Grid
end Shannon.Five

/-!
## Prescribing a final part

The support and the total price stay fixed when the order is changed.
We record the final set and its price, hiding the complementary piece.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e k p a b c f : ℕ}
  {R : Room v d} {S : Room v e} {A B C : Set R.α} {X Y : Set S.α}

def Final (R : Room v d) (A B : Set R.α) (a b : ℕ) : Prop :=
  ∃ D i, D ∪ B = A ∧ i+b = a ∧ Cut R D B i b

lemma Cut.final (h : Cut R A B a b) : Final R (A ∪ B) B (a+b) b :=
  ⟨A,a,rfl,rfl,h⟩

namespace Final

lemma all (h : R.Pays A a) : Final R A A a a :=
  ⟨∅,0,Set.empty_union A,zero_add a,Front.nil.cut h⟩

lemma sub (h : Final R A B a b) : B ⊆ A := by
  obtain ⟨_,_,rfl,_,_⟩ := h
  exact Set.subset_union_right

lemma total (h : Final R A B a b) : R.Pays A a := by
  obtain ⟨_,_,rfl,rfl,H⟩ := h
  exact H.pays

lemma last (h : Final R A B a b) : R.Pays B b := by
  obtain ⟨_,_,_,_,H⟩ := h
  exact H.back

lemma prod (h : Final R A B a b) (g : Final S X Y c f) :
    Final (R.prod S) (A ×ˢ X) (B ×ˢ Y) (a*c) (b*f) := by
  obtain ⟨_,_,rfl,rfl,H⟩ := h
  obtain ⟨_,_,rfl,rfl,G⟩ := g
  exact ⟨_,_,Set.sdiff_union_of_subset (Set.prod_mono Set.subset_union_right Set.subset_union_right),
    by ring,H.prod G⟩

lemma trans (h : Final R A B a b) (g : Final R B C b c) : Final R A C a c := by
  obtain ⟨D,i,rfl,rfl,H⟩ := h
  obtain ⟨E,j,rfl,rfl,G⟩ := g
  have d : Front R D (E ∪ C) i := ⟨H.front,H.sep⟩
  exact ⟨_,_,Set.union_assoc _ _ _,add_assoc _ _ _,(d.cons ⟨G.front,G.sep⟩).cut G.back⟩

lemma list (K : Scale v full d k) (u x y : List ℕ) (n : ℕ)
    (h : peel y [] x = true ∧ peel [] [] y = true ∧
      mask (x ++ y) = mask u ∧ x.length+y.length = n) :
    Final K.room (pts u) (pts y) (n*k) (y.length*k) := by
  rw [← pts_eq h.2.2.1,pts_append,← h.2.2.2,add_mul]
  exact ((K.front h.1).cut (K.plain y h.2.1)).final

end Final

namespace Grid

/-- Peel the two projections separately before using the grid test on
the remaining small rectangle. The list t orders the retained part. -/
lemma carve (K : Lines v d k p) (u w x a y b : List ℕ) (l t keep : Plan) (n : ℕ)
    (h₁ : peel a [] x = true ∧ peel [] [] a = true ∧
      mask (x ++ a) = mask u ∧ x.length+a.length = 36)
    (h₂ : peel b [] y = true ∧ peel [] [] b = true ∧
      mask (y ++ b) = mask w ∧ y.length+b.length = 36)
    (hl : certify a b l t (a.length*b.length-n) 0)
    (ht : certify a b t [] n 0)
    (hb : board (l++t) = board (rect a b) ∧ board t = board keep ∧ n ≤ a.length*b.length) :
    Final (K.room.prod K.room) (pts u ×ˢ pts w) (area keep) (36*k*(36*k)) (n*k*k) := by
  apply ((Final.list K.toScale u x a 36 h₁).prod (Final.list K.toScale w y b 36 h₂)).trans
  have q := front K _ _ _ _ _ _ hl
  have z := (front K _ _ _ _ _ _ ht).ord.pays
  rw [← area_rect,← equate hb.1,← equate hb.2.1,area_append]
  have he := Nat.sub_add_cancel hb.2.2
  rw [show a.length*k*(b.length*k) = ((a.length*b.length-n)*k+0*p)*k+(n*k+0*p)*k by
      rw [← show (a.length*b.length)*k*k = a.length*k*(b.length*k) by ring]
      conv => lhs; rw [← he]
      ring, ← show (n*k+0*p)*k = n*k*k by ring]
  exact (q.cut z).final

end Grid
end Shannon.Five

/-!
## Comparisons of unions of rectangles

A triple of rectangles is ruled out in either of the two positions.
For an ordered sum with an extra set, test the midpoint against one
same-or-later block and one later block or extra letter.
-/

namespace Shannon.Five.Rect
open Tensor

abbrev Box := List ℕ × List ℕ
abbrev Boxes := List Box

def box (x : Box) := pts x.1 ×ˢ pts x.2
def grid (l : Boxes) := l.flatMap fun x => Grid.rect x.1 x.2
def set (l : Boxes) := Grid.area (grid l)

@[simp] lemma nil : set [] = ∅ := rfl
@[simp] lemma append (l t : Boxes) : set (l ++ t) = set l ∪ set t := by
  simp [set,grid]
lemma cons (x l) : set (x::l) = box x ∪ set l := by
  simp [set,grid,box]
@[simp] lemma single (x y : List ℕ) : set [(x,y)] = pts x ×ˢ pts y := by
  simp [cons,box]

lemma eq {l t} (h : Grid.board (grid l) = Grid.board (grid t)) : set l = set t :=
  Grid.equate h

lemma subset {l t} (h : Grid.board (grid l) ||| Grid.board (grid t) = Grid.board (grid t)) :
    set l ⊆ set t := Grid.subset h

def excludes (Y X Z : Boxes) : Bool :=
  Y.all fun y => X.all fun x => Z.all fun z =>
    check y.2 x.2 z.2 || check y.1 x.1 z.1

lemma block {l a} (h : a ∈ set l) : ∃ x ∈ l, a ∈ box x := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    rw [cons] at h
    rcases h with h|h
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨y,hy,ha⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem _ hy,ha⟩

lemma apart {Y X Z} (h : excludes Y X Z = true) : Apart (set Y) (set X) (set Z) := by
  simp only [excludes,List.all_eq_true,Bool.or_eq_true] at h
  intro y x z hy hx hz e
  obtain ⟨a,ha,u⟩ := block hy
  obtain ⟨b,hb,v⟩ := block hx
  obtain ⟨c,hc,w⟩ := block hz
  rcases h a ha b hb c hc with h|h
  · exact (checked h).snd u v w e
  · exact (checked h).fst u v w e

def ordered (t : Boxes) : Boxes → Bool
  | [] => true
  | x::l => peel [] [] x.1 && peel [] [] x.2 && excludes [x] (x::l) (l++t) && ordered t l

def size : Boxes → ℕ
  | [] => 0
  | x::l => x.1.length*x.2.length + size l

variable {T : Graph} {v : Global T} {d k : ℕ} (K : Scale v full d k)

lemma order {l t} (h : ordered t l = true) :
    Order (K.room.prod K.room) (set l) (set t) (size l*k*k) := by
  induction l with
  | nil => simp only [nil,size,zero_mul]; exact .one (K.room.prod K.room).empty .empty
  | cons x l ih =>
    simp only [ordered,Bool.and_eq_true] at h
    have q := apart h.1.2
    rw [cons,nil,Set.union_empty,cons,append] at q
    rw [cons,size,show (x.1.length*x.2.length+size l)*k*k =
      x.1.length*k*(x.2.length*k)+size l*k*k by ring]
    exact .cons (.one ((K.plain _ h.1.1.1).prod (K.plain _ h.1.1.2)) q.flip.l.flip)
      (ih h.2) q.flip.r.flip

end Shannon.Five.Rect

namespace Shannon.Five.Change
open Tensor

variable {T : Graph} {v : Global T} {d e a b : ℕ}
  {R : Room v d} {S : Room v e} {A B : Set S.α} {f : R.α → S.α}

lemma final (h : Change R S f) (p : Final S A B a b) : Final R (f ⁻¹' A) (f ⁻¹' B) a b := by
  obtain ⟨D,i,rfl,rfl,t⟩ := p
  rw [Set.preimage_union]
  exact ⟨_,_,rfl,rfl,h.order t.front,h.pay t.back,h.separate t.sep⟩

end Shannon.Five.Change
