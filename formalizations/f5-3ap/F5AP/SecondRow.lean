module

public import F5AP.Seed

/-!
# Covers for the end of the second row

After the fifth position a passive marker uses L. An old active marker
may use carry letters up to one unrestricted position, then L. For
a later active marker we can discard all restrictions. A new marker
uses V before its origin and N at its origin.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined
open Tensor

variable {T : Graph} {v : Global T} {d e f k p q : ℕ} {R : Room v d} {S : Room v e}
  {A H E B G : Set R.α}

structure Route (α : Type) where
  ordinary : Set α
  passive : Set α
  soft : Set α
  mark : Set α

abbrev anyLetter : Set Tri := Set.univ

def finishRoute : Route (Tri × Tri) :=
  ⟨pts V ×ˢ pts V,pts endL ×ˢ pts endL,
    (anyLetter ×ˢ pts endL) ∪ (pts [85,109] ×ˢ anyLetter),
    (pts endN ×ˢ anyLetter) ∪ (pts V ×ˢ pts endN)⟩

def Route.cons {α : Type} (r : Route α) : Route (Tri × α) :=
  ⟨pts V ×ˢ r.ordinary,pts L ×ˢ r.passive,
    (anyLetter ×ˢ r.passive) ∪ (pts carry ×ˢ r.soft),
    (pts N ×ˢ Set.univ) ∪ (pts V ×ˢ r.mark)⟩

def FitsRoute (R : Room v d) (S : Room v e) (A H E B : Set R.α)
    (r : Route S.α) (q : ℕ) : Prop :=
  ∃ M ⊆ (H ×ˢ r.passive) ∪ ((E ×ˢ r.soft) ∪ ((B ×ˢ Set.univ) ∪ (A ×ˢ r.mark))),
    Order (R.prod S) M (A ×ˢ r.ordinary) q

def pack {α β γ : Type} (x : α × β × γ) := ((x.1,x.2.1),x.2.2)

lemma pack_change (R : Room v d) (K : Room v f) (S : Room v e) :
    Change (R.prod (K.prod S)) ((R.prod K).prod S) pack :=
  ⟨fun _ _ => rfl,⟨regroup,fun _ => rfl⟩,fun _ h => ⟨h.1.1,h.1.2,h.2⟩,mul_assoc _ _ _ |>.symm⟩

lemma FitsRoute.back (K : Lines v f k p) {r : Route S.α}
    (h : FitsRoute (R.prod K.room) S (A ×ˢ pts V)
      (follow A H (E ∪ B) (pts [69] ∪ pts [41]) (pts L)) (E ×ˢ pts carry)
      ((B ×ˢ pts vZ) ∪ fresh A G (pts [69]) (pts [41])) r q) (ga : G ⊆ A) :
    FitsRoute R (K.room.prod S) A H E B r.cons q := by
  obtain ⟨M,hm,o⟩ := h
  have g := (pack_change R K.room S).order o
  rw [show pack ⁻¹' ((A ×ˢ pts V) ×ˢ r.ordinary) = A ×ˢ r.cons.ordinary by
    ext; simp only [pack,Route.cons,Set.mem_preimage,Set.mem_prod,and_assoc]] at g
  refine ⟨_,?_,g⟩
  intro x hx
  rcases hm hx with ⟨⟨hh,hl⟩|⟨he|hb,_⟩|⟨ha,hn⟩,hy⟩|⟨⟨he,hc⟩,hy⟩|⟨f,_⟩|⟨⟨ha,hv⟩,hy⟩
  · exact Or.inl ⟨hh,hl,hy⟩
  · exact Or.inr (Or.inl ⟨he,Or.inl ⟨trivial,hy⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hb,trivial⟩))
  · rw [Seed.n_eq] at hn
    exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inl ⟨hn,trivial⟩⟩))
  · exact Or.inr (Or.inl ⟨he,Or.inr ⟨hc,hy⟩⟩)
  · rcases f with ⟨hb,_⟩|f
    · exact Or.inr (Or.inr (Or.inl ⟨hb,trivial⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(Seed.fresh_sub ga f).1,Or.inl ⟨(Seed.fresh_sub ga f).2,trivial⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inr ⟨hv,hy⟩⟩))

end Shannon.Five.Refined

/-!
## Two end positions for the second row

A middle insertion takes the early band over S, the new mark over A,
then the late band over S. At the penultimate position the entire
old active group instead precedes the new mark.
-/

namespace Shannon.Five
open Tensor Stage

variable {T : Graph} {v : Global T} {d e a q s k p x y : ℕ}
  {R : Room v d} {K : Room v e} {A P H S : Set R.α} {U M W X Y : Set K.α}

lemma Cut.early (h : Cut K X Y x y) (hs : R.Pays S s) (ss : Apart S S A)
    (xm : Apart X M (M ∪ U)) :
    Lead (R.prod K) (S ×ˢ X) ((S ×ˢ Y) ∪ (A ×ˢ M)) (A ×ˢ U) (s*x) := by
  refine ⟨?_, ((h.sep.snd.mix ss.fst).mix ss.fst).left
    ((ss.flip.fst.mix xm.l.snd).mix xm.r.snd)⟩
  rw [Set.union_assoc]
  exact (h.front.prepend hs).extra (ss.fst.mix ss.fst)

def plainGain (k a q : ℕ) := q*(36*k)+a*(2*k)

lemma Stage.plain (h : Stage R A H S q s) (ha : R.Pays A a) (hm : K.Pays M (2*k))
    (f : Cut K X Y (29*k) (7*k)) (mm : Apart M M U)
    (vm : Apart (X ∪ Y) M (M ∪ U)) (my : Apart M Y U) :
    Split (R.prod K) (A ×ˢ U) ((H ×ˢ (X ∪ Y)) ∪ (A ×ˢ M))
      (S ×ˢ Y) (A ×ˢ M) (plainGain k a q) (s*(7*k)) (a*(2*k)) := by
  obtain ⟨P,i,h,hc,rfl⟩ := h
  have xm := vm.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl
  have ym := vm.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl
  have groups : Groups (R.prod K) (S ×ˢ Y) (A ×ˢ M) (s*(7*k)) (a*(2*k)) :=
    ⟨h.pay.prod f.back,ha.prod hm,h.ss.fst.left ym.l.snd⟩
  have pa := h.passive.passive (Q := X ∪ Y) f.pays vm
  rw [show S ×ˢ (X ∪ Y) = (S ×ˢ X) ∪ (S ×ˢ Y) from Set.prod_union,Set.union_assoc] at pa
  refine ⟨⟨_,_,⟨pa.cons (f.early h.pay h.ss xm),groups.joint,
    (h.ss.fst.left ym.r.snd).union (my.snd.left mm.snd)⟩,?_,?_⟩,groups⟩
  · rintro _ ((⟨hp,hx⟩|⟨hs,hx⟩)|⟨hs,hy⟩|t)
    · exact Or.inl ⟨hc (Or.inl hp),hx⟩
    · exact Or.inl ⟨hc (Or.inr hs),Or.inl hx⟩
    · exact Or.inl ⟨hc (Or.inr hs),Or.inr hy⟩
    · exact Or.inr t
  · unfold plainGain
    ring

lemma Stage.last (h : Stage R A H S q s) (ha : R.Pays A a)
    (hm : K.Pays M (2*k)) (hw : K.Pays W (36*k)) (f : Cut K X Y (25*k) (8*k+p))
    (mm : Apart M M U) (mw : Apart W M (M ∪ U)) (xm : Apart X M (M ∪ U))
    (my : Apart M Y ((M ∪ U) ∪ Y)) (hp : 3*k ≤ p) :
    ∃ B ⊆ Five.follow A H S M W, Order (R.prod K) B (A ×ˢ U) (gain k p a q s) := by
  obtain ⟨P,i,h,hc,rfl⟩ := h
  have pa := h.passive.passive (Q := X ∪ Y) hw mw
  rw [show S ×ˢ (X ∪ Y) = (S ×ˢ X) ∪ (S ×ˢ Y) from Set.prod_union,Set.union_assoc] at pa
  have v := (f.early h.pay h.ss xm)
  have w : Lead (R.prod K) (A ×ˢ M) (S ×ˢ Y) (A ×ˢ U) (a*(2*k)) :=
    ⟨.one (ha.prod hm) (my.l.l.flip.snd.mix mm.snd),my.r.snd.mix my.l.r.snd⟩
  have r := w.close (.one (h.pay.prod f.back) h.ss.fst)
  rw [Set.union_comm] at r
  have l := pa.close (v.close r)
  refine ⟨(P ×ˢ W) ∪ ((S ×ˢ X) ∪ ((S ×ˢ Y) ∪ (A ×ˢ M))),?_,?_⟩
  · exact Set.union_subset_union (Set.prod_mono (Set.Subset.trans Set.subset_union_left hc) Set.Subset.rfl)
        (by rw [← Set.union_assoc,← Set.prod_union]
            exact Set.union_subset_union (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) Set.Subset.rfl)
  · convert l using 1
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [gain,Nat.add_sub_cancel_left]
    ring

end Shannon.Five

/-!
## Completing the second row on the last two positions

Retain seven letters on later marks but just two on old marks. These
two letters account for the second alternative in the soft cover.
-/

namespace Shannon.Five.Refined
open Tensor Stage

variable {T : Graph} {v : Global T} {d e k p a q s b : ℕ} {R : Room v e}
  {A H E B : Set R.α} (K : Lines v d k p)

def endPrice (k p a q s b : ℕ) : ℕ :=
  gain k p (a*(36*k)) (plainGain k a q) (s*(2*k)+b*(7*k)+a*(2*k))

lemma end_vm : Apart (pts endL) (pts endN) (pts endN ∪ pts V) := by
  rw [← pts_append]
  exact checked (by decide +kernel)

lemma end_mm : Apart (pts endN) (pts endN) (pts V) := checked (by decide +kernel)

lemma endCut : Cut K.room (pts endEarly) (pts endLate.flatten) (25*k) (8*k+p) := by
  have t := K.pay endLate 8 1 (by decide +kernel)
  rw [one_mul] at t
  exact (K.toScale.front (l := endEarly) (by decide +kernel)).cut t

lemma close (h : Split R A H E B q s b) (ha : R.Pays A a) (hp : 3*k ≤ p) :
    FitsRoute R (K.room.prod K.room) A H E B finishRoute (endPrice k p a q s b) := by
  have m := K.toScale.plain endN (by decide)
  have t := K.toScale.plain endTail (by decide +kernel)
  have l := (K.toScale.front (l := endFront) (by decide +kernel)).cut t
  have u := end_vm
  rw [endL,pts_append] at u
  have e := h.stage.plain ha m l end_mm u (checked (by decide +kernel))
  have f := Final.list K.toScale endTail (endTail.take 5) [85,109] 7 (by decide +kernel)
  rw [Set.union_prod,add_mul] at e
  have g := e.trim ((h.cuts.prod t t).trim ((Final.all h.cuts.first).prod f))
  have v := K.toScale.plain V (by decide +kernel)
  have w := K.toScale.plain endL (by decide +kernel)
  obtain ⟨M,hm,o⟩ := g.stage.last (ha.prod v) m w (endCut K) end_mm end_vm
    (by rw [← pts_append]; exact checked (by decide +kernel))
    (by rw [← pts_append,← pts_append]; exact checked (by decide +kernel)) hp
  have r := (pack_change R K.room K.room).order o
  rw [show pack ⁻¹' ((A ×ˢ pts V) ×ˢ pts V) = A ×ˢ finishRoute.ordinary by
    ext; simp only [pack,finishRoute,Set.mem_preimage,Set.mem_prod,and_assoc]] at r
  refine ⟨_,?_,r⟩
  rw [← pts_append] at hm
  intro x hx
  rcases hm hx with ⟨⟨hh,hl⟩|⟨ha,hn⟩,hy⟩|⟨t|⟨ha,hn⟩,_⟩|⟨⟨ha,hv⟩,hy⟩
  · exact Or.inl ⟨hh,hl,hy⟩
  · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inl ⟨hn,trivial⟩⟩))
  · rcases t with ⟨he,hc⟩|⟨hb,_⟩
    · exact Or.inr (Or.inl ⟨he,Or.inr ⟨hc,trivial⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hb,trivial⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inl ⟨hn,trivial⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inr ⟨hv,hy⟩⟩))

end Shannon.Five.Refined

/-!
## Restarting the pair cuts

The four old pivot letters and the first two positions no longer impose
a restriction on the ordinary suffix. For the oldest groups the 74 in
the retained triples separates them from both projections of a pair.
The remaining groups use the position where their own mark was made.
-/

namespace Shannon.Five.Refined.Seed
open Tensor Stage Grid

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)
  {α : Type} [AddCommMonoid α]

def vPlus := pts (71::vg)

lemma pair_guard :
    Apart (live (pts V) vPlus (pts N) (pts [69]) (pts [41]) (pts vZ))
      (area vPair) (pts V ×ˢ pts V) := by
  simp only [live,vPair,area_append,area_rect]
  repeat' first | apply Apart.union | apply Apart.left
  all_goals first | apply Apart.fst; exact checked (by decide +kernel)
                  | apply Apart.snd; exact checked (by decide +kernel)

lemma new_guard {A B G : Set α} {D : Set (α × Tri)}
    (e : D ⊆ A ×ˢ vPlus) (u : G ⊆ A) :
    Apart (((fresh A G (pts [69]) (pts [41])) ×ˢ pts vZ) ∪
      fresh (A ×ˢ pts V) D (pts [69]) (pts [41]))
      (regroup ⁻¹' (B ×ˢ area vPair)) ((A ×ˢ pts V) ×ˢ pts V) := by
  rintro ⟨⟨y,i⟩,j⟩ ⟨⟨x,r⟩,t⟩ ⟨⟨z,l⟩,m⟩ hy ⟨_,hd⟩ ⟨⟨_,hl⟩,hm⟩ eq
  refine pair_guard (x := (r,t)) (y := (i,j)) (z := (l,m)) ?_ hd ⟨hl,hm⟩
    (congrArg (fun a => (a.1.2,a.2)) eq)
  rcases hy with ⟨h,hz⟩|⟨h,hi⟩|⟨⟨_,hv⟩,hj⟩
  · exact Or.inl ⟨(fresh_sub u h).2,hz⟩
  · exact Or.inr (Or.inl ⟨(e h).2,hi⟩)
  · exact Or.inr (Or.inr ⟨hv,hj⟩)

def reset4 := regroup ⁻¹' (a2 ×ˢ area vPair)
def reset5 := reset4 ×ˢ pts vg
def reset6 := regroup ⁻¹' (reset4 ×ˢ area vPair)
def a6 := a5 ×ˢ pts V
def h6 := follow a5 h5 (old5 ∪ new5) (pts [69] ∪ pts [41]) (pts L)
def old6 := old5 ×ˢ pts carry
def new6 := (new5 ×ˢ pts vZ) ∪ fresh a5 reset5 (pts [69]) (pts [41])
def t5 (k : ℕ) := r2 k*(50*k*k)*(7*k)
def t6 (k : ℕ) := r2 k*(50*k*k)*(50*k*k)

lemma vPlus_pair : area vPair ⊆ (Set.univ : Set Tri) ×ˢ vPlus := by
  simp only [vPair,area_append,area_rect]
  exact Set.union_subset (Set.prod_mono (Set.subset_univ _) (pts_sub (by decide)))
    (Set.prod_mono (Set.subset_univ _) (pts_sub (by decide)))

lemma new4_guard : Apart new4 reset4 a4 := by
  have f : g1 ⊆ a1 := by
    rw [g1,a1,a0,← area_rect]
    exact subset (by decide +kernel)
  have g : g3 ⊆ a2 ×ˢ vPlus := by
    have z : area vPair ⊆ pts V ×ˢ pts V := by rw [← area_rect]; exact subset (by decide +kernel)
    rintro _ ⟨h,i⟩
    exact ⟨⟨f h,(z i).1⟩,(vPlus_pair i).2⟩
  exact new_guard g (Set.prod_mono f (pts_sub (by decide)))

lemma wide4 : reset4 ⊆ (a2 ×ˢ wide) ×ˢ wide := by
  rintro _ ⟨h,h'⟩
  exact ⟨⟨h,(wide_pair h').1⟩,(wide_pair h').2⟩

lemma protect5 : Apart (old5 ∪ new5) reset5 a5 := by
  have g := around_guard (P := core) (Q := a2) (R := a2)
  exact (g.mono Set.Subset.rfl (Set.prod_mono wide4 wide_one) Set.Subset.rfl).union
    ((new4_guard.fst).union
      ((v_guard.mono Set.subset_union_left Set.Subset.rfl Set.Subset.rfl).snd.union
       (v_guard.mono Set.subset_union_right Set.Subset.rfl Set.Subset.rfl).snd))

lemma protect6 : Apart (old6 ∪ new6) reset6 a6 := by
  have w : reset6 ⊆ (reset4 ×ˢ wide) ×ˢ wide := by
    rintro _ ⟨h,h'⟩
    exact ⟨⟨h,(wide_pair h').1⟩,(wide_pair h').2⟩
  have w' := Set.Subset.trans w
    (Set.prod_mono (Set.prod_mono wide4 Set.Subset.rfl) Set.Subset.rfl)
  have g := around_guard (P := core) (Q := a2) (R := a2)
  have f : reset4 ⊆ a4 := by
    have z : area vPair ⊆ pts V ×ˢ pts V := by rw [← area_rect]; exact subset (by decide +kernel)
    rintro _ ⟨h,i⟩
    exact ⟨⟨h,(z i).1⟩,(z i).2⟩
  have c : g4 ⊆ a4 := by
    have u : g1 ⊆ a1 := by rw [g1,a1,a0,← area_rect]; exact subset (by decide +kernel)
    have z : area vPair ⊆ pts V ×ˢ pts V := by rw [← area_rect]; exact subset (by decide +kernel)
    rintro _ ⟨⟨hi,hj⟩,hl⟩
    exact ⟨⟨⟨u hi,(z hj).1⟩,(z hj).2⟩,pts_sub (l := vg) (r := V) (by decide) hl⟩
  unfold new6 new5
  rw [Set.union_prod,Set.union_assoc]
  exact (g.fst.mono Set.Subset.rfl w' Set.Subset.rfl).union
    ((new4_guard.fst.fst.mono Set.Subset.rfl w Set.Subset.rfl).union
      (new_guard (Set.prod_mono f (pts_sub (l := vg) (r := 71::vg) (by decide))) c))

lemma recut4 : Final (room4 K) a4 reset4 (r4 k) (r2 k*(50*k*k)) := by
  have t := (Final.all (cut2 K).total).pair (vPair_final K)
  rw [← mul_assoc (_*_) (36*k) (36*k)] at t
  exact t

lemma recut5 : Final (room5 K) a5 reset5 (r5 k) (t5 k) :=
  (recut4 K).prod (v_final K)

lemma recut6 : Final ((room5 K).prod K.room) a6 reset6 (r5 k*(36*k)) (t6 k) := by
  have h := (recut4 K).pair (vPair_final K)
  rw [← mul_assoc] at h
  exact h

end Shannon.Five.Refined.Seed

/-!
## The second row after the reset

For length eleven there are four more ordinary positions after position
five, and for length twelve there are five. We use a common first
extension, then either one more pair and a single position, or two pairs.
-/

namespace Shannon.Five.Refined
open Tensor Stage Seed

structure Weights where
  a : ℕ
  q : ℕ
  s : ℕ
  b : ℕ
  g : ℕ

namespace Weights

def add (k p g : ℕ) (u : Weights) : Weights :=
  ⟨u.a*(36*k),gain k p u.a u.q (u.s+u.b),u.s*(6*k),costTail k u.a u.g u.b,g⟩

def single (k p : ℕ) (u : Weights) := u.add k p (u.g*(7*k))
def pair (k p : ℕ) (u : Weights) := (u.single k p).add k p (u.g*(50*k*k))
def output (k p : ℕ) (u : Weights) := endPrice k p u.a u.q u.s u.b

end Weights

variable {T : Graph} {v : Global T} {d e k p : ℕ}
  {R : Room v e} {A H E B G : Set R.α} {u : Weights}

structure Ready (R : Room v e) (A H E B G : Set R.α) (u : Weights) : Prop where
  split : Split R A H E B u.q u.s u.b
  cut : Final R A G u.a u.g
  protect : Apart (E ∪ B) G A

def nextH {α : Type} (A H E B : Set α) :=
  follow A H (E ∪ B) (pts [69] ∪ pts [41]) (pts L)
def nextE {α : Type} (E : Set α) := E ×ˢ pts carry
def nextB {α : Type} (A G B : Set α) :=
  (B ×ˢ pts vZ) ∪ fresh A G (pts [69]) (pts [41])

lemma next_subset {α : Type} {A E B G : Set α} :
    nextE E ∪ nextB A G B ⊆ live A G (E ∪ B) (pts [69]) (pts [41]) (pts vZ) := by
  rw [live,Set.union_prod,Set.union_assoc]
  exact Set.union_subset_union (Set.prod_mono Set.Subset.rfl carry_sub) Set.Subset.rfl

variable (K : Lines v d k p) (hp : 3*k ≤ p)

namespace Ready

include hp

lemma step (h : Ready R A H E B G u) :
    Split (R.prod K.room) (A ×ˢ pts V) (nextH A H E B) (nextE E) (nextB A G B)
      (gain k p u.a u.q (u.s+u.b)) (u.s*(6*k)) (costTail k u.a u.g u.b) :=
  (h.split.step h.cut h.protect (v_position K) hp).trim
    ((Final.all h.split.cuts.first).prod (carry_final K))

lemma single (h : Ready R A H E B G u) :
    Ready (R.prod K.room) (A ×ˢ pts V) (nextH A H E B) (nextE E) (nextB A G B)
      (G ×ˢ pts vg) (u.single k p) :=
  ⟨h.step K hp,h.cut.prod (v_final K),
    (guard (R := R) (K := K.room) (Z := pts vZ) h.protect v_guard).mono next_subset
      Set.Subset.rfl Set.Subset.rfl⟩

lemma pair (h : Ready R A H E B G u) :
    Ready ((R.prod K.room).prod K.room) ((A ×ˢ pts V) ×ˢ pts V)
      (nextH (A ×ˢ pts V) (nextH A H E B) (nextE E) (nextB A G B)) (nextE (nextE E))
      (nextB (A ×ˢ pts V) (G ×ˢ pts vg) (nextB A G B)) (regroup ⁻¹' (G ×ˢ Grid.area vPair))
      (u.pair k p) := by
  have r := h.cut.pair (vPair_final K)
  rw [← mul_assoc u.a] at r
  have f := guardPair (R := R) (K := K.room) h.protect v_pair
  exact ⟨(h.single K hp).step K hp,r,
    f.mono (next_subset.trans (Set.union_subset_union
      (Set.prod_mono next_subset Set.Subset.rfl) Set.Subset.rfl)) Set.Subset.rfl Set.Subset.rfl⟩

lemma done (h : Ready R A H E B G u) :
    FitsRoute R (K.room.prod K.room) A H E B finishRoute (u.output k p) :=
  close K h.split h.cut.total hp

end Ready

def width (d : ℕ) : ℕ → ℕ
  | 0 => d*d
  | n+1 => d*width d n

def tail (K : Lines v d k p) : (n : ℕ) → Room v (width d n)
  | 0 => K.room.prod K.room
  | n+1 => K.room.prod (tail K n)

def path (K : Lines v d k p) : (n : ℕ) → Route (tail K n).α
  | 0 => finishRoute
  | n+1 => (path K n).cons

def start6 (k p : ℕ) : Weights :=
  Weights.add k p (t6 k) ⟨r5 k,q5 k p,e5 k,b5 k,t5 k⟩

def q11 (k p : ℕ) := (((start6 k p).pair k p).single k p).output k p
def q12 (k p : ℕ) := (((start6 k p).pair k p).pair k p).output k p

include hp

lemma ready5 : Ready (room5 K) a5 h5 old5 new5 reset5 ⟨r5 k,q5 k p,e5 k,b5 k,t5 k⟩ :=
  ⟨step5 K hp,recut5 K,protect5⟩

lemma ready6 : Ready ((room5 K).prod K.room) a6 h6 old6 new6 reset6 (start6 k p) :=
  ⟨(ready5 K hp).step K hp,recut6 K,protect6⟩

lemma second11 : FitsRoute (room5 K) (tail K 4) a5 h5 old5 new5 (path K 4) (q11 k p) := by
  have a := ready6 K hp
  have b := a.single K hp
  have c := a.pair K hp
  have r := (c.single K hp).done K hp
  have h := (r.back K c.cut.sub).back K b.cut.sub
  exact (h.back K a.cut.sub).back K (recut5 K).sub

lemma second12 : FitsRoute (room5 K) (tail K 5) a5 h5 old5 new5 (path K 5) (q12 k p) := by
  have a := ready6 K hp
  have b := a.single K hp
  have c := a.pair K hp
  have r := (c.pair K hp).done K hp
  have h := ((r.back K (c.single K hp).cut.sub).back K c.cut.sub).back K b.cut.sub
  exact (h.back K a.cut.sub).back K (recut5 K).sub

end Shannon.Five.Refined

/-!
## Four possibilities for the marker prefix

A marker left at the pivot eventually uses the passive route or has
two carry letters at the beginning. A mark in the first two positions
that goes passive by position five only needs the passive restriction
from position six. The last case covers all subsequent origins.
-/

namespace Shannon.Five.Refined
open Tensor Seed

def pivotKeep := (pts B ×ˢ pts carry) ×ˢ pts carry
def markKeep := ((a0 ×ˢ pts N) ×ˢ pts carry) ∪ (a1 ×ˢ pts N)
def loose {α : Type} (r : Route α) := anyLetter ×ˢ anyLetter ×ˢ anyLetter ×ˢ r.passive

def secondSet {α : Type} (r : Route α) :=
  (pivotAny ×ˢ r.cons.cons.cons.passive) ∪
  (((pivotKeep ∪ markKeep) ×ˢ r.cons.cons.cons.soft) ∪
   ((markAny ×ˢ loose r) ∪ (a2 ×ˢ r.cons.cons.cons.mark)))

abbrev Head := (Tri × Tri) × Tri

def arrange {α : Type} (x : Head × Tri × Tri × Tri × α) :=
  ((((x.1,x.2.1),x.2.2.1),x.2.2.2.1),x.2.2.2.2)

variable {T : Graph} {v : Global T} {d e k p q : ℕ} (K : Lines v d k p)
  {S : Room v e} {r : Route S.α}

lemma arrange_change (S : Room v e) :
    Change ((room2 K).prod (K.room.prod (K.room.prod (K.room.prod S))))
      ((room5 K).prod S) arrange :=
  ⟨fun _ _ => rfl, ⟨fun x => (x.1.1.1.1,x.1.1.1.2,x.1.1.2,x.1.2,x.2),fun _ => rfl⟩,
    fun _ h => ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩,by simp only [mul_assoc]⟩

lemma o2sub : o2 ⊆ pivotKeep :=
  Set.prod_mono (Set.prod_mono (pts_sub (by decide)) Set.Subset.rfl) Set.Subset.rfl

lemma n1sub : n1 ⊆ a0 ×ˢ pts N := fresh_sub (pts_sub (by decide))

include K in
lemma n2sub : n2 ⊆ a1 ×ˢ pts N := fresh_sub (cut1 K).sub

include K in
lemma core_sub : core ⊆ pivotKeep ∪ markKeep :=
  Set.union_subset_union o2sub (Set.union_subset_union (Set.prod_mono n1sub Set.Subset.rfl) (n2sub K))

include K in
lemma cover_sub {α : Type} (r : Route α) :
    arrange ⁻¹' ((h5 ×ˢ r.passive) ∪ ((old5 ×ˢ r.soft) ∪
      ((new5 ×ˢ Set.univ) ∪ (a5 ×ˢ r.mark)))) ⊆ secondSet r := by
  have f : l2 ∪ n2 ⊆ markAny := Set.union_subset_union
    (Set.prod_mono n1sub (Set.subset_univ _)) (n2sub K)
  have h₃ := fresh_sub (cut2 K).sub
  have h₄ := fresh_sub (cut3 K).sub
  have h₅ := fresh_sub (cut4 K).sub
  rintro ⟨x,i,j,l,t⟩ h
  have q₃ (hc : (x,i) ∈ new3) : (x,i,j,l,t) ∈ secondSet r :=
    Or.inr (Or.inr (Or.inr ⟨(h₃ hc).1,Or.inl ⟨(h₃ hc).2,trivial⟩⟩))
  have q₄ (hc : ((x,i),j) ∈ new4) : (x,i,j,l,t) ∈ secondSet r := by
    rcases hc with ⟨hc,_⟩|hc
    · exact q₃ hc
    · exact Or.inr (Or.inr (Or.inr ⟨(h₄ hc).1.1,Or.inr ⟨(h₄ hc).1.2,Or.inl ⟨(h₄ hc).2,trivial⟩⟩⟩))
  have late (hm : x ∈ markAny) (ht : t ∈ r.passive) : (x,i,j,l,t) ∈ secondSet r :=
    Or.inr (Or.inr (Or.inl ⟨hm,trivial,trivial,trivial,ht⟩))
  have soft (hp : x ∈ o2) (hu : (i,j,l,t) ∈ r.cons.cons.cons.soft) :
      (x,i,j,l,t) ∈ secondSet r := Or.inr (Or.inl ⟨Or.inl (o2sub hp),hu⟩)
  rcases h with ⟨h,ht⟩|⟨h,ht⟩|⟨h,_⟩|⟨⟨⟨⟨ha,hv⟩,hw⟩,hu⟩,ht⟩
  · simp only [h5,h4,h3,follow,Seed.n_eq] at h
    rcases h with ⟨h,hl⟩|⟨hs,_⟩|⟨⟨⟨ha,hi⟩,hj⟩,hn⟩
    · rcases h with ⟨h,hj⟩|⟨hs,_⟩|⟨⟨ha,hi⟩,hn⟩
      · rcases h with ⟨hx|hx,hi⟩|⟨hx|hx,_⟩|⟨ha,hn⟩
        · exact Or.inl ⟨hx,hi,hj,hl,ht⟩
        · exact late hx ht
        · exact soft hx (Or.inl ⟨trivial,hj,hl,ht⟩)
        · exact late (f hx) ht
        · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inl ⟨hn,trivial⟩⟩))
      · rcases hs with (⟨hx,hi⟩|⟨hx,_⟩)|hc
        · exact soft hx (Or.inr ⟨hi,Or.inl ⟨trivial,hl,ht⟩⟩)
        · exact late (f hx) ht
        · exact q₃ hc
      · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inr ⟨hi,Or.inl ⟨hn,trivial⟩⟩⟩))
    · rcases hs with (⟨⟨hx,hi⟩,hj⟩|⟨⟨hx,_⟩,_⟩)|hc
      · exact soft hx (Or.inr ⟨hi,Or.inr ⟨hj,Or.inl ⟨trivial,ht⟩⟩⟩)
      · exact late (f hx) ht
      · exact q₄ hc
    · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inr ⟨hi,Or.inr ⟨hj,Or.inl ⟨hn,trivial⟩⟩⟩⟩))
  · have g : cube ⊆ block3 (pts carry) := (cube_final K).sub
    have m := g h.2
    exact Or.inr (Or.inl ⟨core_sub K h.1,Or.inr ⟨m.1.1,Or.inr ⟨m.1.2,Or.inr ⟨m.2,ht⟩⟩⟩⟩)
  · rcases h with ⟨hc,_⟩|hc
    · exact q₄ hc
    · have a := h₅ hc
      exact Or.inr (Or.inr (Or.inr ⟨a.1.1.1,Or.inr ⟨a.1.1.2,Or.inr ⟨a.1.2,Or.inl ⟨a.2,trivial⟩⟩⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha,Or.inr ⟨hv,Or.inr ⟨hw,Or.inr ⟨hu,ht⟩⟩⟩⟩))

lemma second (h : FitsRoute (room5 K) S a5 h5 old5 new5 r q) :
    ∃ M ⊆ secondSet r,
      Order ((room2 K).prod (K.room.prod (K.room.prod (K.room.prod S)))) M
        (a2 ×ˢ r.cons.cons.cons.ordinary) q := by
  obtain ⟨M,hm,h⟩ := h
  have g := (arrange_change K S).order h
  rw [show arrange ⁻¹' (a5 ×ˢ r.ordinary) = a2 ×ˢ r.cons.cons.cons.ordinary by
    ext; simp only [Set.mem_preimage,arrange,a5,a4,a3,Route.cons,Set.mem_prod,and_assoc]] at g
  exact ⟨_,(Set.preimage_mono hm).trans (cover_sub K r),g⟩

end Shannon.Five.Refined
