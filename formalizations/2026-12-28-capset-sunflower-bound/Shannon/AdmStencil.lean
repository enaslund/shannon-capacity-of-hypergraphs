module

public import Shannon.AdmBasis
public import Shannon.AdmBinaryStep

@[expose] public section

/-!
# Arithmetic for products on finite sets of positions

The first four slots are free, two for each orientation. Every other
ordinary slot represents a specified contact of value one. The low bit
distinguishes copies of that contact. A final binary string is priced
at level zero, where its discount covers the cost of the whole string.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear Region Finset

def stencil (s : Book) (i : ℕ) : Tr Linear :=
  if i < 4 then (if i < 2 then head basic else (head basic).swap)
  else fixed (s.aux (i/2 - 2))

structure MatchWorld (V : Global adm) (s : Book) (y : ℕ → ℝ) (w : World) : Prop where
  models : ∀ i j, Represents y (vec (stencil s i) j) (fun x => w x (2*i) j)
  known : ∀ x, N4 x → ∀ i, 4 ≤ i → unit V (w x (2*i))
  free : ∀ x i, i < 4 → w x (2*i) = vec (if i < 2 then head x else (head x).swap)
  valid : ∀ t, Pulse.Valid V t (w.spans t)
  placed : ∀ x t i, w x (pin t i) = ![1,0,(w.spans t).h*(Adm.lam V)⁻¹]

def uniqueFree (s : Layout) (i : ℕ) : Prop :=
  i < 4 ∧ (∀ j : Fin 4, s.mask.testBit j = decide (j.val=i)) ∧
    (s.tail.map Prod.snd).getD 0 = 0

instance (s : Layout) (i : ℕ) : Decidable (uniqueFree s i) := by unfold uniqueFree; infer_instance

def Paid (V : Global adm) (y : ℕ → ℝ) (w : World) (s : Layout) (i : ℕ) (p : Linear) :=
  ∃ f, Represents y p f ∧ ∀ x, N4 x → IndexedClass V w.spans (w x) s i (f x)

def PaidSplit (V : Global adm) (y : ℕ → ℝ) (w : World) (s : Layout) (p q : Linear) :=
  ∃ f g, Represents y p f ∧ Represents y q g ∧
    ∀ x, N4 x → DividedAt V w.spans (w x) s (f x) (g x)

variable {V : Global adm} {y : ℕ → ℝ} {b : Book} {w : World}
    {s t : Layout} {j : ℕ} {p q r : Linear} {B : Bank Term}

lemma Live.world {f : Family} (h : Live V b y f) :
    ∃ w, ∀ z, Reverse.Agrees y z → MatchWorld V b z w := by
  have k := h.aux
  unfold Duo at k
  choose a ha using k
  choose spans hs using Pulse.exists_span V
  let normal (x : Four ℝ) (i : ℕ) := vec (if i < 4 then
    (if i < 2 then head x else (head x).swap) else a (i/2 - 2))
  let weight (x : Four ℝ) (i : ℕ) := if i%2 = 0 then normal x (i/2)
    else ![1,0,(spans (Nat.unpair (i/2)).1).h*(Adm.lam V)⁻¹]
  have he (x i) : weight x (2*i) = normal x i := by simp [weight]
  refine ⟨⟨weight,spans⟩,fun z e₀ => ?_⟩
  refine ⟨?_,?_,?_,hs,?_⟩
  · intro i j
    change Represents _ _ (fun x => weight x (2*i) j)
    simp only [he,stencil,normal]
    by_cases e : i < 4
    · simp only [ite_eq_left e]
      by_cases u : i < 2
      · simp only [ite_eq_left u]
        exact basis_ok.head.vec j
      · simp only [ite_eq_right u]
        exact basis_ok.head.swap.vec j
    · simp only [ite_eq_right e]
      exact (fixed_ok ((ha _).1.aux_change e₀)).vec j
  · intro x _ i hi
    change unit V (weight x (2*i))
    rw [he]
    simp only [normal,ite_eq_right (not_lt.mpr hi)]
    exact (ha _).2
  · intro x i hi
    change weight x (2*i) = _
    simp only [he,normal,ite_eq_left hi]
  · intro x t i
    change weight x (pin t i) = ![1,0,(spans t).h*(Adm.lam V)⁻¹]
    have e : pin t i / 2 = Nat.pair t i := by unfold pin; omega
    have f : pin t i % 2 ≠ 0 := by unfold pin; omega
    simp only [weight,ite_eq_right f,e,Nat.unpair_pair]

lemma MatchWorld.bound (h : MatchWorld V b y w) {i : ℕ} (e : uniqueFree s i)
    {a d c : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    Costs V (space (w ⟨a,d,c,0⟩) s.ordinary) (A V a d c) := by
  let x : Four ℝ := ⟨a,d,c,0⟩
  have hx : N4 x := ⟨ha.le,hd.le,hc.le,le_rfl⟩
  let z := fun j => if j = 2*i then A V a d c else 1
  have k {j} (hj : j < 4) : j ∈ s.bits ↔ j = i := by
    have hj' : s.mask.testBit j = decide (j=i) := e.2.1 ⟨j,hj⟩
    simp [Layout.bits,hj']
  have g : 2*i ∈ s.ordinary := mem_image.mpr ⟨i,(k e.1).mpr rfl,rfl⟩
  have p (l : ℕ) (hl : l ∈ s.ordinary) : Costs V (ground Target.signed (w x l)) (z l) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    unfold z
    split
    next hi =>
      have he : j = i := by omega
      subst j
      rw [h.free x i e.1]
      split
      · exact ground_cost V Target.signed hx.head.vec ⟨0,ha⟩
      · rw [A_swap V a d c]
        exact ground_cost V Target.signed (N3.vec (x := ⟨a,c,d⟩) ⟨ha.le,hc.le,hd.le⟩) ⟨0,ha⟩
    next hi =>
      have hu := h.known x hx j (le_of_not_gt fun hj' => hi (congrArg (2*·) ((k hj').mp hj)))
      exact (whole Target.signed V hu.1 hu.2).1
  have q := space_cost s.ordinary p
  simpa [z,g] using q

lemma MatchWorld.close (h : MatchWorld V b y w) {i : ℕ} (e : uniqueFree s i)
    {a d c l m n : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 < c)
    (hl : IndexedClass V w.spans (w ⟨a,d,c,0⟩) s 0 l)
    (hm : IndexedClass V w.spans (w ⟨a,d,c,0⟩) s 1 m)
    (hn : IndexedClass V w.spans (w ⟨a,d,c,0⟩) s 2 n) :
    A V l m n ≤ A V a d c := by
  have cost := h.bound e ha hd hc
  cases ht : s.tail with
  | none => exact close_classes cost (hl.plain ht) (hm.plain ht) (hn.plain ht)
  | some u =>
    obtain ⟨t,j⟩ := u
    have hj : j = 0 := by simpa [ht] using e.2.2
    subst j
    let x : Four ℝ := ⟨a,d,c,0⟩
    let r := w.spans t
    let B := A V 1 0 (r.h*(Adm.lam V)⁻¹)
    have p (i : ℕ) (hi : i ∈ pins t r.n) : Costs V (ground Target.signed (w x i)) B := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [h.placed]
      exact ground_cost V Target.signed (Pulse.column_nn V r.nn) ⟨0,zero_lt_one⟩
    have q : Costs V (space (w x) (pins t r.n)) (B^r.n) := by
      simpa [pins,prod_image (pin_injective t).injOn] using space_cost (pins t r.n) p
    have g : Costs V (space (w x) (s.ordinary ∪ pins t r.n)) (A V a d c * B^r.n) := by
      refine (cost.cross q).map (fun f => (f,f)) ?_ ?_
      · intro _ _ _ h i hi
        exact (mem_union.mp hi).elim (h.1 i) (h.2 i)
      · intro f
        exact (prod_union (s.even_pins t r.n)).symm
    obtain ⟨f,rfl,hf⟩ := hl
    obtain ⟨o,rfl,ho⟩ := hm
    obtain ⟨k,rfl,hk⟩ := hn
    simp only [Layout.group,Layout.average,ht,Pulse.Span.avg] at hf ho hk ⊢
    have hp : 0 ≤ Pulse.factor t := (Real.exp_pos _).le
    rw [A_scale V _ _ _ _ hp]
    refine (mul_le_mul_of_nonneg_left (close_classes g (hf _) (ho _) (hk _)) hp).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Target.signed.nonneg V _) (h.valid t).1

lemma Paid.zero : Paid V y w s j 0 := ⟨_,Represents.zero,fun _ _ => IndexedClass.zero⟩

lemma Paid.start (h : Paid V y w s 1 p) : PaidSplit V y w s p 0 := by
  obtain ⟨f,h,e⟩ := h
  exact ⟨f,_,h,Represents.zero,fun x hx => (e x hx).start⟩

lemma PaidSplit.swap (h : PaidSplit V y w s p q) : PaidSplit V y w s q p := by
  obtain ⟨f,g,h,k,e⟩ := h
  exact ⟨g,f,k,h,fun x hx => (e x hx).swap⟩

lemma PaidSplit.forget (h : PaidSplit V y w s p q) : Paid V y w s 1 p := by
  obtain ⟨f,g,h,_,e⟩ := h
  exact ⟨f,h,fun x hx => (e x hx).forget⟩

lemma MatchWorld.point (h : MatchWorld V b y w) (i : ℕ) (j : Sign) :
    Paid V y w (Layout.slot i) j.val (vec (stencil b i) j) := by
  refine ⟨_,h.models _ _,fun x hx => IndexedClass.of_plain rfl ?_⟩
  rw [show (Layout.slot i).ordinary = {2*i} from Layout.group_slot i 0]
  have hp := initial_point V (w := w x) (j := 2*i) (fun j => (h.models i j).nonneg x hx) j
  fin_cases j <;> exact hp

def paired (z : Tr Term) (p : Tr Linear) (j : Sign) :=
  scale z.b (vec p j) + scale z.a p.a

lemma MatchWorld.pair (hy : Box y) (h : MatchWorld V b y w) {z : Tr Term} (hz : Supports V y z)
    (i : ℕ) (j : Sign) (e : j ≠ 0) :
    Paid V y w (Layout.slot i) (j.val+2) (paired z (stencil b i) j) := by
  obtain ⟨f,a,d⟩ := hz
  refine ⟨_,((h.models i j).scale a.2.1).plus hy ((h.models i 0).scale a.1),fun x hx =>
    IndexedClass.of_plain rfl ?_⟩
  rw [show (Layout.slot i).ordinary = {2*i} from Layout.group_slot i 0]
  have g : Nonneg (w x (2*i)) := fun j => (h.models i j).nonneg x hx
  have c := initial_pair V (w := w x) (j := 2*i) g j e
  have l := Can.le c (add_nonneg (mul_nonneg a.2.1.1 (g j)) (mul_nonneg a.1.1 (g 0)))
    (d.binary a.1.1 a.2.1.1 a.2.2.1 (g j) (g 0))
  fin_cases j
  · exact (e rfl).elim
  · exact l
  · exact l

/-- Keep all the linear terms on the side containing a free slot.
On the opposite side only the constant coefficient is needed. -/
def crossPrice (s : Layout) (p q : Linear) :=
  if s.mask &&& 15 = 0 then Linear.scale p.c q else Linear.scale q.c p

private lemma constant_bound {p : Linear} {f : Linear.Value} (h : Represents y p f) :
    ∃ a, OK y p.c a ∧ ∀ x, N4 x → a ≤ f x := by
  obtain ⟨a,u,e,v,h⟩ := h
  exact ⟨a,e,fun x hx => (le_add_of_nonneg_right (dot4_nn v.nn hx)).trans (h _ hx)⟩

lemma crossPrice_ok {p q : Linear} {f g : Linear.Value}
    (h : Represents y p f) (k : Represents y q g) :
    Represents y (crossPrice s p q) (fun x => f x*g x) := by
  unfold crossPrice
  split
  · obtain ⟨a,ha,le⟩ := constant_bound h
    obtain ⟨b,u,e,v,z⟩ := k.scale ha
    exact ⟨b,u,e,v,fun x hx => (z _ hx).trans
      (mul_le_mul_of_nonneg_right (le _ hx) (k.nonneg x hx))⟩
  · obtain ⟨a,ha,le⟩ := constant_bound k
    obtain ⟨b,u,e,v,z⟩ := h.scale ha
    exact ⟨b,u,e,v,fun x hx => (z _ hx).trans
      ((mul_comm a (f x)).le.trans (mul_le_mul_of_nonneg_left (le _ hx) (h.nonneg x hx)))⟩

def rectangleSum (s : Layout) (B : Bank Term) (u v : ℕ → Linear) (T : Tree) :=
  T.run B.prices (fun i => crossPrice s (u (i/5)) (v (i%5)))

lemma merge_ok (hy : Box y) (G : Good V y B)
    {u v : ℕ → Linear} (hu : ∀ i, Paid V y w s i (u i)) (hv : ∀ i, Paid V y w t i (v i))
    (d : s.Separate t) {T : Tree} (hc : classCheck j T = true) :
    Paid V y w (s.combine t) j (rectangleSum s B u v T) := by
  obtain ⟨D,h⟩ := G.choose
  unfold Paid at hu hv
  choose f hf using hu
  choose g hg using hv
  let a (x : Four ℝ) := fun i => f i x
  let c (x : Four ℝ) := fun i => g i x
  refine ⟨_,h.run hy (w := fun x => rectMass (a x) (c x))
    (v := fun i => crossPrice s (u (i/5)) (v (i%5))) ?_ T,fun x hx => ?_⟩
  · intro i
    exact crossPrice_ok (hf _).1 (hg _).1
  · exact IndexedClass.merge d h.honest (fun i => (hf i).2 x hx) (fun i => (hg i).2 x hx) hc

def mainForm (z : Tr Term) (p q r : Linear) :=
  head (scale z.a p + scale z.b q + scale z.c r).l

lemma finish_ok (hy : Box y) (h : MatchWorld V b y w) {z : Tr Term}
    (hz : Supports V y z) {i : ℕ} (e : uniqueFree s i)
    (hp : Paid V y w s 0 p) (hq : Paid V y w s 1 q) (hr : Paid V y w s 2 r) :
    Supports V y (mainForm z p q r) := by
  obtain ⟨u,a,g⟩ := hz
  obtain ⟨_,x,hx⟩ := hp
  obtain ⟨_,v,hv⟩ := hq
  obtain ⟨_,t,ht⟩ := hr
  apply (((x.scale a.1).plus hy (v.scale a.2.1)).plus hy (t.scale a.2.2)).supports
  intro l m n hl hm hn
  have k : N4 ⟨l,m,n,0⟩ := ⟨hl.le,hm.le,hn.le,le_rfl⟩
  exact (g.closed a.1.1 a.2.1.1 a.2.2.1 (x.nonneg _ k) (v.nonneg _ k) (t.nonneg _ k)).trans
    (h.close e hl hm hn (hx _ k) (hv _ k) (ht _ k))

end Shannon.Adm.Partition
