module

public import F5AP.Upper

/-!
# Two cuts in the active list

Separate the oldest group E from the rest. At a new position we may
retain only a final part of E times the last band. Sometimes we also
track a second cut, just after B in the order (E,B,C).
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor Stage

variable {T : Graph} {v : Global T} {d e a b c g q s t k p : ℕ}
  {R : Room v d} {K : Room v e} {A G H E B C D : Set R.α}
  {U I J W X Y Z : Set K.α}

def follow {α β : Type} (A H S : Set α) (M O : Set β) :=
  (H ×ˢ O) ∪ ((S ×ˢ (Set.univ : Set β)) ∪ (A ×ˢ M))

def extra (k a g : ℕ) := g*k+a*k
def costTail (k a g b : ℕ) := b*(11*k)+extra k a g

lemma Stage.follow (h : Stage R A H E q s)
    (t : Final R A G a g) (sg : Apart E G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Stage (R.prod K) (A ×ˢ U) (Five.follow A H E (I ∪ J) W)
      ((E ×ˢ Z) ∪ fresh A G I J) (gain k p a q s) (costTail k a g s) :=
  (h.step t sg f hp).widen <| Set.union_subset_union Set.Subset.rfl
    (Set.union_subset_union (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) Set.Subset.rfl)

structure Split (R : Room v d) (A H E B : Set R.α) (q s b : ℕ) : Prop where
  stage : Stage R A H (E ∪ B) q (s+b)
  cuts : Groups R E B s b

namespace Split

lemma trim (h : Split R A H E B q s b) (f : Final R E D s t) :
    Split R A H D B q t b := ⟨h.stage.trim (h.cuts.trim f),h.cuts.keep f⟩

lemma widen (h : Split R A H E B q s b) (f : H ⊆ D) :
    Split R A D E B q s b := ⟨h.stage.widen f,h.cuts⟩

lemma step (h : Split R A H E B q s b) (t : Final R A G a g) (sg : Apart (E ∪ B) G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Split (R.prod K) (A ×ˢ U) (follow A H (E ∪ B) (I ∪ J) W)
      (E ×ˢ Z) ((B ×ˢ Z) ∪ fresh A G I J)
      (gain k p a q (s+b)) (s*(11*k)) (costTail k a g b) := by
  have hs := h.stage.follow t sg f hp
  have r := groups f t h.stage.pays h.stage.protect sg
  rw [Set.union_prod,add_mul] at r
  simp only [costTail,extra,Set.union_prod,Set.union_assoc,add_mul,add_assoc] at hs
  exact ⟨hs,r.left (h.cuts.prod f.late.back f.late.back)⟩

end Split

/-- Maintain the second cut between positions two and five. -/
structure Three (R : Room v d) (A H E B C : Set R.α) (q s b c : ℕ) : Prop where
  split : Split R A H (E ∪ B) C q (s+b) c
  old : Groups R E B s b

namespace Three

lemma trim (h : Three R A H E B C q s b c) (f : Final R E D s t) :
    Three R A H D B C q t b c :=
  ⟨h.split.trim (h.old.trim f),h.old.keep f⟩

lemma merge (h : Three R A H E B C q s b c) :
    Split R A H E (B ∪ C) q s (b+c) := by
  have h' := h.split.stage
  rw [Set.union_assoc,add_assoc] at h'
  exact ⟨h',h.split.cuts.left h.old⟩

lemma step (h : Three R A H E B C q s b c)
    (t : Final R A G a g) (sg : Apart ((E ∪ B) ∪ C) G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Three (R.prod K) (A ×ˢ U) (follow A H ((E ∪ B) ∪ C) (I ∪ J) W)
      (E ×ˢ Z) (B ×ˢ Z) ((C ×ˢ Z) ∪ fresh A G I J)
      (gain k p a q (s+b+c)) (s*(11*k)) (b*(11*k)) (costTail k a g c) := by
  have r := h.split.step t sg f hp
  rw [Set.union_prod,add_mul] at r
  exact ⟨r,h.old.prod f.late.back f.late.back⟩

end Three

lemma Split.firstStep (h : Split R A H E B q s b)
    (t : Final R A G a g) (sg : Apart (E ∪ B) G A)
    (f : Position K U I J W X Y Z k p) (hp : 3*k ≤ p) :
    Three (R.prod K) (A ×ˢ U) (follow A H (E ∪ B) (I ∪ J) W)
      (E ×ˢ Z) (B ×ˢ Z) (fresh A G I J)
      (gain k p a q (s+b)) (s*(11*k)) (b*(11*k)) (extra k a g) := by
  have hs := h.stage.follow t sg f hp
  have r := groups f t h.stage.pays h.stage.protect sg
  rw [Set.union_prod,add_mul] at r
  unfold costTail at hs
  rw [Set.union_prod,add_mul] at hs
  exact ⟨⟨hs,r⟩,h.cuts.prod f.late.back f.late.back⟩

end Shannon.Five

/-!
## A final set of 76 triples

Among words of length three on the six carry letters, keep those in
which the first occurrence of 66 or 74 exists and is 74. After removing
66 from one position there are no proper progressions in that position.
-/

namespace Shannon.Five.Refined
open Tensor

def quiet := pts [3,118,88,55]
def good := pts [74]
def wide := pts [66,7,71,44,81,114,86,118,120]

def keep {α : Type} (A B : Set α) := (quiet ×ˢ B) ∪ (good ×ˢ A)
def cube := regroup ⁻¹' keep (pts carry ×ˢ pts carry) (keep (pts carry) good)
def block3 {α : Type} (X : Set α) := (X ×ˢ X) ×ˢ X

variable {T : Graph} {v : Global T} {d e k p a b : ℕ} (K : Lines v d k p)
  {S : Room v e} {U W : Set S.α}

lemma carry_final : Final K.room (pts vZ) (pts carry) (11*k) (6*k) :=
  Final.list K.toScale vZ leave carry 11 (by decide +kernel)

lemma keep_final (f : Final S U W a b) :
    Final (K.room.prod S) (pts carry ×ˢ U) (keep U W) (6*k*a) (4*k*b+k*a) := by
  have h : Groups K.room quiet good (4*k) k :=
    ⟨K.toScale.plain [3,118,88,55] (by decide),atom K 74,
      by unfold quiet good; rw [← pts_append]; exact checked (by decide)⟩
  have g : Final K.room (pts carry) (quiet ∪ good) (6*k) (4*k+k) := by
    unfold quiet good
    rw [← pts_append,show 4*k+k = 5*k by ring]
    exact Final.list K.toScale carry [66] ([3,118,88,55]++[74]) 6 (by decide)
  apply (g.prod (.all f.total)).trans
  rw [Set.union_prod, add_mul]
  exact (h.prod f.total f.total).trim ((Final.all h.first).prod f)

lemma cube_final :
    Final ((K.room.prod K.room).prod K.room) (block3 (pts carry)) cube
      (6*k*(6*k)*(6*k)) (76*k*k*k) := by
  have h : Final K.room (pts carry) good (6*k) k := by
    simpa [good] using Final.list K.toScale carry [66,3,118,88,55] [74] 6 (by decide)
  have f := (keep_final K (keep_final K h)).regroup
  rw [ungroup] at f
  convert f using 1 <;> first | rfl | ring

lemma wide_one : pts vg ⊆ wide := pts_sub (by decide +kernel)

lemma wide_pair : Grid.area vPair ⊆ wide ×ˢ wide := by
  simp only [vPair,Grid.area_append,Grid.area_rect]
  exact Set.union_subset (Set.prod_mono (pts_sub (by decide +kernel)) (pts_sub (by decide +kernel)))
    (Set.prod_mono (pts_sub (by decide +kernel)) (pts_sub (by decide +kernel)))

lemma cube_guard : Apart cube (block3 wide) (block3 (pts V)) := by
  have e : Apart good wide (pts V) := checked (by decide +kernel)
  have q : Apart (keep (pts carry) good) (wide ×ˢ wide) (pts V ×ˢ pts V) :=
    e.snd.union e.fst
  have w : Apart (keep (pts carry ×ˢ pts carry) (keep (pts carry) good)) (wide ×ˢ wide ×ˢ wide)
      (pts V ×ˢ pts V ×ˢ pts V) := q.snd.union e.fst
  exact fun y x z hy hx hz h => w (y := regroup y) (x := regroup x) (z := regroup z)
    hy ⟨hx.1.1,hx.1.2,hx.2⟩ ⟨hz.1.1,hz.1.2,hz.2⟩ (congrArg regroup h)

end Shannon.Five.Refined

/-!
## The old groups at the fifth cut

The original pivot group uses a smaller rectangle than groups one
and two. Put group one first to trim it, then order by the last three
positions and cut all three groups down to the common 76 triples.
-/

namespace Shannon.Five
open Tensor

variable {T : Graph} {v : Global T} {d e k p a b c f x y z : ℕ}
  {R : Room v d} {K : Room v e}
  {A B C F : Set R.α} {X Y Z : Set K.α}

lemma Groups.remove (u : Groups R A (B ∪ C) a (b+c)) (w : Groups R B C b c)
    (s : Apart B A (A ∪ (B ∪ C))) (g : Final R B F b f)
    (t : Final K X Y x y) (r : Final K Y Z y z) :
    Final (R.prod K) ((A ×ˢ Y) ∪ ((B ∪ C) ×ˢ X)) ((A ∪ (F ∪ C)) ×ˢ Z)
      (a*y+(b+c)*x) ((a+(f+c))*z) := by
  have ac := u.restrict Set.Subset.rfl Set.subset_union_right u.first w.last
  have h : Groups (R.prod K) (B ×ˢ X) ((A ×ˢ Y) ∪ (C ×ˢ X)) (b*x) (a*y+c*x) := by
    refine ⟨w.first.prod t.total,(ac.prod t.last t.total).joint,?_⟩
    exact (s.r.l.flip.fst.mix w.sep.flip.l.flip.fst).left
      ((s.l.fst.mix s.r.r.fst).left (s.r.r.flip.fst.mix w.sep.flip.r.flip.fst))
  have h₁ := h.trim (g.prod (.all t.total))
  rw [Set.union_left_comm,Set.union_left_comm (F ×ˢ X),← Set.union_prod,← Set.union_prod,
    add_left_comm,add_left_comm (f*x),← add_mul,← add_mul] at h₁
  have h₂ := u.restrict Set.Subset.rfl (Set.union_subset_union g.sub Set.Subset.rfl)
    u.first (w.keep g).joint
  exact h₁.trans ((h₂.equalize t).trans ((Final.all h₂.joint).prod r))

namespace Refined

variable (K : Lines v e k p)

def wrap {α : Type} (x : ((α × Tri) × Tri) × Tri) := (x.1.1.1,((x.1.1.2,x.1.2),x.2))

lemma wrap_change : Change (((R.prod K.room).prod K.room).prod K.room)
    (R.prod ((K.room.prod K.room).prod K.room)) wrap :=
  ⟨fun _ _ => rfl,⟨fun u => (((u.1,u.2.1.1),u.2.1.2),u.2.2),fun _ => rfl⟩,
    fun _ h => ⟨⟨⟨h.1,h.2.1.1⟩,h.2.1.2⟩,h.2.2⟩,by simp only [mul_assoc]⟩

def around {α : Type} (A : Set α) (X : Set ((Tri × Tri) × Tri)) :=
  wrap ⁻¹' (A ×ˢ X)

def triple {α : Type} (A : Set α) (U W X : Set Tri) := ((A ×ˢ U) ×ˢ W) ×ˢ X

lemma around_block {α : Type} (A : Set α) (U W X : Set Tri) :
    wrap ⁻¹' (A ×ˢ (U ×ˢ W) ×ˢ X) = triple A U W X := by
  ext; simp only [Set.mem_preimage,Set.mem_prod,wrap,triple]; tauto

lemma around_guard {α : Type} [AddCommMonoid α] {P Q R : Set α} :
    Apart (around P cube) (triple Q wide wide wide) (triple R (pts V) (pts V) (pts V)) := by
  intro y x z hy hx hz e
  let f (i : ((α × Tri) × Tri) × Tri) := ((i.1.1.2,i.1.2),i.2)
  exact cube_guard (x := f x) (y := f y) (z := f z) hy.2
    ⟨⟨hx.1.1.2,hx.1.2⟩,hx.2⟩ ⟨⟨hz.1.1.2,hz.1.2⟩,hz.2⟩ (congrArg f e)

lemma retain (u : Groups R A (B ∪ C) a (b+c)) (w : Groups R B C b c)
    (s : Apart B A (A ∪ (B ∪ C))) (g : Final R B F b f) :
    Final (((R.prod K.room).prod K.room).prod K.room)
      (triple A (pts carry) (pts carry) (pts vZ) ∪ triple (B ∪ C) (pts vZ) (pts vZ) (pts vZ))
      (around (A ∪ (F ∪ C)) cube)
      (a*(6*k)*(6*k)*(11*k)+(b+c)*(11*k)*(11*k)*(11*k)) ((a+(f+c))*(76*k*k*k)) := by
  have h := carry_final K
  have ix := (h.prod h).prod (Final.all h.total)
  have iy := ((Final.all (h.last.prod h.last)).prod h).trans (cube_final K)
  have r := (wrap_change (R := R) K).final (u.remove w s g ix iy)
  simp only [Set.preimage_union,around_block] at r
  simp only [mul_assoc] at r ⊢
  exact r

end Refined
end Shannon.Five

/-!
## Starting the second row at the pivot

Positions are appended on the right, starting at position zero. After
two extensions retain only the product of the two six-letter suffixes
in the active group from the pivot.
-/

namespace Shannon.Five.Refined.Seed
open Tensor Stage Grid

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

abbrev room1 := K.room.prod K.room
abbrev room2 := (room1 K).prod K.room

def a0 := pts C
def g0 := pts [72,73,29]
def s0 := pts [56,19,28,13]
def a1 := a0 ×ˢ pts V
def g1 := area cPair
def o1 := s0 ×ˢ pts vZ
def n1 := fresh a0 g0 (pts [69]) (pts [41])
def a2 := a1 ×ˢ pts V
def g2 := g1 ×ˢ pts vg
def o2 := (s0 ×ˢ pts carry) ×ˢ pts carry
def l2 := n1 ×ˢ pts vZ
def n2 := fresh a1 g1 (pts [69]) (pts [41])

def q1 (k p : ℕ) := gain k p (36*k) (17*k) (4*k)
def b1 (k : ℕ) := extra k (36*k) (3*k)
def q2 (k p : ℕ) := gain k p (36*k*(36*k)) (q1 k p) (4*k*(11*k)+b1 k)
def e2 (k : ℕ) := 4*k*(6*k)*(6*k)
def b2 (k : ℕ) := extra k (36*k*(36*k)) (22*k*k)
def u2 (k : ℕ) := b1 k*(11*k)+b2 k

lemma init : Stage K.room a0 (pts B) s0 (17*k) (4*k) := by
  let m := B.take 13
  have h := K.toScale.order (l := m) (t := [56,19,28,13]++C)
    (by decide +kernel) (by decide +kernel)
  rw [pts_append] at h
  refine ⟨pts m,13*k,⟨⟨h,?_⟩,K.toScale.plain [56,19,28,13] (by decide),
    checked (by decide +kernel)⟩,?_,by ring⟩
  · unfold s0 a0
    rw [← pts_append]
    exact checked (by decide +kernel)
  · unfold s0
    rw [← pts_append]
    exact pts_sub (by decide +kernel)

lemma cut0 : Final K.room a0 g0 (36*k) (3*k) :=
  Final.list K.toScale C (C.take 33) [72,73,29] 36 (by decide +kernel)

lemma cut1 : Final (room1 K) a1 g1 (36*k*(36*k)) (22*k*k) := cPair_final K
lemma cut2 : Final (room2 K) a2 g2 (36*k*(36*k)*(36*k)) (22*k*k*(7*k)) :=
  (cut1 K).prod (v_final K)

def h1 := (pts B ×ˢ (Set.univ : Set Tri)) ∪ (a0 ×ˢ pts N)
def pivotAny := (pts B ×ˢ (Set.univ : Set Tri)) ×ˢ (Set.univ : Set Tri)
def markAny := ((a0 ×ˢ pts N) ×ˢ (Set.univ : Set Tri)) ∪ (a1 ×ˢ pts N)
def h2 := pivotAny ∪ markAny

lemma n_eq : pts [69] ∪ pts [41] = pts N := (pts_append _ _).symm

lemma fresh_sub {α : Type} {A G : Set α} (h : G ⊆ A) :
    fresh A G (pts [69]) (pts [41]) ⊆ A ×ˢ pts N := by
  rw [← n_eq,Set.prod_union]
  exact Set.union_subset_union (Set.prod_mono h Set.Subset.rfl) Set.Subset.rfl

lemma step1 (hp : 3*k ≤ p) : Split (room1 K) a1 h1 o1 n1 (q1 k p) (4*k*(11*k)) (b1 k) := by
  have e : Apart s0 g0 a0 := checked (by decide +kernel)
  have h := init K
  refine ⟨(h.follow (cut0 K) e (v_position K) hp).widen ?_,
    groups (v_position K) (cut0 K) h.pays h.protect e⟩
  rw [n_eq]
  exact Set.union_subset
    (Set.Subset.trans (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) Set.subset_union_left)
    (Set.union_subset_union (Set.prod_mono h.sub Set.Subset.rfl) Set.Subset.rfl)

lemma step2 (hp : 3*k ≤ p) :
    Split (room2 K) a2 h2 o2 (l2 ∪ n2) (q2 k p) (e2 k) (u2 k) := by
  have h := step1 K hp
  have g := h.firstStep (cut1 K) c_pair (v_position K) hp
  have r := ((Final.all (init K).pays).prod (carry_final K)).prod (carry_final K)
  refine ((g.trim r).merge).widen ?_
  have f : h1 ×ˢ (Set.univ : Set Tri) ⊆ h2 := by
    unfold h1 h2 pivotAny markAny
    rw [Set.union_prod]
    exact Set.union_subset_union Set.Subset.rfl Set.subset_union_left
  rw [n_eq]
  exact Set.union_subset ((Set.prod_mono Set.Subset.rfl (Set.subset_univ _)).trans f)
    (Set.union_subset ((Set.prod_mono h.stage.sub Set.Subset.rfl).trans f)
      (Set.Subset.trans Set.subset_union_right Set.subset_union_right))

lemma born12 (hp : 3*k ≤ p) : Groups (room2 K) l2 n2 (b1 k*(11*k)) (b2 k) := by
  have h := step1 K hp
  have m := groups (v_position K) (cut1 K) h.cuts.last
    (h.stage.protect.mono Set.subset_union_right Set.subset_union_right Set.Subset.rfl)
    (c_pair.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl)
  exact m

def core := o2 ∪ ((n1 ×ˢ pts carry) ∪ n2)
def corePrice (k : ℕ) := e2 k + (b1 k*(6*k)+b2 k)

include K in
lemma swap :
    Apart l2 o2 (o2 ∪ (l2 ∪ n2)) := by
  have a : n1 ⊆ a0 ×ˢ pts N := fresh_sub (pts_sub (by decide +kernel))
  have u : n2 ⊆ a1 ×ˢ pts N := fresh_sub (cPair_final K).sub
  have e : Apart (pts N) (pts carry) (pts carry ∪ (pts N ∪ pts V)) := by
    rw [← pts_append,← pts_append]
    exact checked (by decide +kernel)
  exact ((e.l.snd.fst).mix (e.r.l.snd.fst.mix e.r.r.snd.fst)).mono
    (Set.prod_mono a Set.Subset.rfl) Set.Subset.rfl
    (Set.union_subset_union Set.Subset.rfl (Set.union_subset_union
      (Set.prod_mono a Set.Subset.rfl) u))

end Shannon.Five.Refined.Seed

/-!
## Positions three to five in the second row

Until the reset at position five the cut pairs start at the pivot.
The two internal cuts follow the pivot group and the first two marks.
-/

namespace Shannon.Five.Refined.Seed
open Tensor Stage Grid

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

abbrev room3 := (room2 K).prod K.room
abbrev room4 := (room3 K).prod K.room
abbrev room5 := (room4 K).prod K.room

def s2 := o2 ∪ (l2 ∪ n2)

def a3 := a2 ×ˢ pts V
def g3 := regroup ⁻¹' (g1 ×ˢ area vPair)
def h3 := follow a2 h2 s2 (pts [69] ∪ pts [41]) (pts L)
def old3 := o2 ×ˢ pts carry
def mid3 := (l2 ∪ n2) ×ˢ pts vZ
def new3 := fresh a2 g2 (pts [69]) (pts [41])
def s3 := (old3 ∪ mid3) ∪ new3

def a4 := a3 ×ˢ pts V
def g4 := g3 ×ˢ pts vg
def h4 := follow a3 h3 s3 (pts [69] ∪ pts [41]) (pts L)
def old4 := old3 ×ˢ pts carry
def mid4 := mid3 ×ˢ pts vZ
def new4 := (new3 ×ˢ pts vZ) ∪ fresh a3 g3 (pts [69]) (pts [41])
def s4 := (old4 ∪ mid4) ∪ new4

def a5 := a4 ×ˢ pts V
def h5 := follow a4 h4 s4 (pts [69] ∪ pts [41]) (pts L)
def old5 := around core cube
def new5 := (new4 ×ˢ pts vZ) ∪ fresh a4 g4 (pts [69]) (pts [41])

/-! Price symbols mirror the products above. -/

def r2 (k : ℕ) := 36*k*(36*k)*(36*k)
def r3 (k : ℕ) := r2 k*(36*k)
def r4 (k : ℕ) := r3 k*(36*k)
def r5 (k : ℕ) := r4 k*(36*k)
def t2 (k : ℕ) := 22*k*k*(7*k)
def t3 (k : ℕ) := 22*k*k*(50*k*k)
def t4 (k : ℕ) := t3 k*(7*k)
def q3 (k p : ℕ) := gain k p (r2 k) (q2 k p) (e2 k+u2 k)
def e3 (k : ℕ) := e2 k*(6*k)
def u3 (k : ℕ) := u2 k*(11*k)
def b3 (k : ℕ) := extra k (r2 k) (t2 k)
def q4 (k p : ℕ) := gain k p (r3 k) (q3 k p) (e3 k+u3 k+b3 k)
def e4 (k : ℕ) := e3 k*(6*k)
def u4 (k : ℕ) := u3 k*(11*k)
def b4 (k : ℕ) := costTail k (r3 k) (t3 k) (b3 k)
def q5 (k p : ℕ) := gain k p (r4 k) (q4 k p) (e4 k+u4 k+b4 k)
def e5 (k : ℕ) := corePrice k * (76*k*k*k)
def b5 (k : ℕ) := costTail k (r4 k) (t4 k) (b4 k)

lemma cut3 : Final (room3 K) a3 g3 (r3 k) (t3 k) := by
  have h := (cut1 K).pair (vPair_final K)
  rw [← mul_assoc] at h
  exact h

lemma cut4 : Final (room4 K) a4 g4 (r4 k) (t4 k) :=
  (cut3 K).prod (v_final K)

lemma carry_sub : pts carry ⊆ pts vZ := pts_sub (by decide)

lemma sub2 : s2 ⊆ live a1 g1 (o1 ∪ n1) (pts [69]) (pts [41]) (pts vZ) := by
  unfold live
  rw [Set.union_prod, Set.union_assoc]
  exact Set.union_subset_union
    (Set.prod_mono (Set.prod_mono Set.Subset.rfl carry_sub) carry_sub) Set.Subset.rfl

lemma sub3 : s3 ⊆ live a2 g2 s2 (pts [69]) (pts [41]) (pts vZ) := by
  unfold live s2
  rw [Set.union_prod]
  exact Set.union_subset_union
    (Set.union_subset_union (Set.prod_mono Set.Subset.rfl carry_sub) Set.Subset.rfl) Set.Subset.rfl

lemma sub4 : s4 ⊆ live a3 g3 s3 (pts [69]) (pts [41]) (pts vZ) := by
  unfold live s3
  rw [Set.union_prod, Set.union_prod, Set.union_assoc (_ ∪ _)]
  exact Set.union_subset_union
    (Set.union_subset_union (Set.prod_mono Set.Subset.rfl carry_sub) Set.Subset.rfl) Set.Subset.rfl

include K in
lemma guard2 : Apart s2 g2 a2 :=
  (guard (R := room1 K) (K := K.room) (Z := pts vZ) c_pair v_guard).mono sub2 Set.Subset.rfl Set.Subset.rfl

include K in
lemma guard3 : Apart s3 g3 a3 :=
  (guardPair (R := room1 K) (K := K.room) c_pair v_pair).mono
    (sub3.trans (Set.union_subset_union (Set.prod_mono sub2 Set.Subset.rfl) Set.Subset.rfl))
    Set.Subset.rfl Set.Subset.rfl

include K in
lemma guard4 : Apart s4 g4 a4 :=
  (guard (R := room3 K) (K := K.room) (Z := pts vZ) (guard3 K) v_guard).mono sub4 Set.Subset.rfl Set.Subset.rfl

lemma step3 (hp : 3*k ≤ p) :
    Three (room3 K) a3 h3 old3 mid3 new3 (q3 k p) (e3 k) (u3 k) (b3 k) := by
  have h := step2 K hp
  exact (h.firstStep (cut2 K) (guard2 K) (v_position K) hp).trim
    ((Final.all h.cuts.first).prod (carry_final K))

lemma step4 (hp : 3*k ≤ p) :
    Three (room4 K) a4 h4 old4 mid4 new4 (q4 k p) (e4 k) (u4 k) (b4 k) := by
  have h := step3 K hp
  exact (h.step (cut3 K) (guard3 K) (v_position K) hp).trim
    ((Final.all h.old.first).prod (carry_final K))

lemma step5 (hp : 3*k ≤ p) :
    Split (room5 K) a5 h5 old5 new5 (q5 k p) (e5 k) (b5 k) := by
  have h := (step4 K hp).step (cut4 K) (guard4 K) (v_position K) hp
  have f := (Final.all (step1 K hp).cuts.last).prod (carry_final K)
  have t := retain (R := room2 K) (A := o2) (B := l2) (C := n2) (F := n1 ×ˢ pts carry)
    (b := b1 k*(11*k)) (c := b2 k) K (step2 K hp).cuts (born12 K hp) (swap K) f
  exact h.split.trim t

end Shannon.Five.Refined.Seed
