module

public import Shannon.AdmOffer
public import Shannon.AdmDivided

@[expose] public section

/-!
# Arithmetic for products on finite sets of positions

A position below 512 is free, and has one of the two orientations.
A position at least 512 is a specified contact of value one. Its
low eight bits distinguish copies of that contact. Several different
orders of multiplication can thus be used on the same product.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear Region

abbrev World := Four ℝ → Assignment

def stencil (s : Book) (i : ℕ) : Tr Linear :=
  if i < 512 then (if i < 256 then head basic else (head basic).swap)
  else fixed (s.aux (i/256 - 2))

def MatchWorld (V : Global adm) (s : Book) (y : ℕ → ℝ) (w : World) :=
  (∀ i j, Represents y (vec (stencil s i) j) (fun x => w x i j)) ∧
  (∀ x, N4 x → ∀ i, Nonneg (w x i)) ∧
  (∀ x, N4 x → ∀ i, 512 ≤ i → unit V (w x i)) ∧
  (∀ x i, i < 512 → w x i = vec (if i < 256 then head x else (head x).swap))

def uniqueFree (s : Mask) (i : ℕ) : Prop :=
  i ∈ s ∧ i < 512 ∧ ∀ j ∈ s, j ≠ i → 512 ≤ j

instance (s : Mask) (i : ℕ) : Decidable (uniqueFree s i) := by unfold uniqueFree; infer_instance

def Paid (V : Global adm) (y : ℕ → ℝ) (w : World) (s : Mask) (i : ℕ) (p : Linear) :=
  ∃ f, Represents y p f ∧ ∀ x, N4 x → Class V (w x) s i (f x)

def PaidSplit (V : Global adm) (y : ℕ → ℝ) (w : World) (s : Mask) (p q : Linear) :=
  ∃ f g, Represents y p f ∧ Represents y q g ∧ ∀ x, N4 x → Divided V (w x) s (f x) (g x)

variable {V : Global adm} {y : ℕ → ℝ} {b : Book} {w : World}
    {s t : Mask} {j : ℕ} {p q r : Linear} {B : Bank Term}

lemma Live.world {f : Family} (h : Live V b y f) :
    ∃ w, MatchWorld V b y w := by
  have k := h.aux
  unfold Duo at k
  choose a ha using k
  let weight (x : Four ℝ) (i : ℕ) := vec (if i < 512 then
    (if i < 256 then head x else (head x).swap) else a (i/256 - 2))
  have he (i j) : Represents y (vec (stencil b i) j) (fun x => weight x i j) := by
    unfold stencil weight
    by_cases e : i < 512
    · simp only [ite_eq_left e]
      by_cases u : i < 256
      · simp only [ite_eq_left u]
        exact basis_ok.head.vec j
      · simp only [ite_eq_right u]
        exact basis_ok.head.swap.vec j
    · simp only [ite_eq_right e]
      exact (fixed_ok (ha _).1).vec j
  refine ⟨weight,he,fun x hx i j => (he i j).nonneg x hx,?_,?_⟩
  · intro x _ i hi
    simp only [weight,ite_eq_right (not_lt.mpr hi)]
    exact (ha _).2
  · intro x i hi
    simp only [weight,ite_eq_left hi]

lemma MatchWorld.bound (h : MatchWorld V b y w) {i : ℕ} (e : uniqueFree s i)
    {a d c : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    Costs V (space (w ⟨a,d,c,0⟩) s) (A V a d c) := by
  let x : Four ℝ := ⟨a,d,c,0⟩
  have hx : N4 x := ⟨ha.le,hd.le,hc.le,le_rfl⟩
  let z := fun j => if j = i then A V a d c else 1
  have p (j : ℕ) (hj : j ∈ s) : Costs V (ground Target.signed (w x j)) (z j) := by
    unfold z
    split
    next hi =>
      subst j
      rw [h.2.2.2 x i e.2.1]
      split
      · exact ground_cost V Target.signed hx.head.vec ⟨0,ha⟩
      · rw [A_swap V a d c]
        exact ground_cost V Target.signed (N3.vec (x := ⟨a,c,d⟩) ⟨ha.le,hc.le,hd.le⟩) ⟨0,ha⟩
    next hi =>
      have hu := h.2.2.1 x hx j (e.2.2 j hj hi)
      exact (whole Target.signed V hu.1 hu.2).1
  have q := space_cost s p
  simpa [z,e.1] using q

lemma Paid.zero : Paid V y w s j 0 := ⟨_,Represents.zero,fun _ _ => Or.inl rfl⟩

lemma Paid.start (h : Paid V y w s 1 p) : PaidSplit V y w s p 0 := by
  obtain ⟨f,h,e⟩ := h
  exact ⟨f,_,h,Represents.zero,fun x hx => start_divided (e x hx)⟩

lemma PaidSplit.swap (h : PaidSplit V y w s p q) : PaidSplit V y w s q p := by
  obtain ⟨f,g,h,k,e⟩ := h
  exact ⟨g,f,k,h,fun x hx => (e x hx).swap⟩

lemma PaidSplit.forget (h : PaidSplit V y w s p q) : Paid V y w s 1 p := by
  obtain ⟨f,g,h,_,e⟩ := h
  exact ⟨f,h,fun x hx => (e x hx).forget⟩

lemma MatchWorld.point (h : MatchWorld V b y w) (i : ℕ) (j : Sign) :
    Paid V y w {i} j.val (vec (stencil b i) j) := by
  refine ⟨_,h.1 _ _,fun x hx => ?_⟩
  have hp := initial_point V (w := w x) (j := i) (h.2.1 x hx i) j
  fin_cases j <;> exact hp

def paired (z : Tr Term) (p : Tr Linear) (j : Sign) :=
  scale z.b (vec p j) + scale z.a p.a

lemma MatchWorld.pair (hy : Box y) (h : MatchWorld V b y w) {z : Tr Term} (hz : Supports V y z)
    (i : ℕ) (j : Sign) (e : j ≠ 0) :
    Paid V y w {i} (j.val+2) (paired z (stencil b i) j) := by
  obtain ⟨f,a,d⟩ := hz
  refine ⟨_,((h.1 i j).scale a.2.1).plus hy ((h.1 i 0).scale a.1),fun x hx => ?_⟩
  have g := h.2.1 x hx i
  have c := initial_pair V (w := w x) (j := i) g j e
  have l := Can.le c (add_nonneg (mul_nonneg a.2.1.1 (g j)) (mul_nonneg a.1.1 (g 0)))
    (d.binary a.1.1 a.2.1.1 a.2.2.1 (g j) (g 0))
  fin_cases j
  · exact (e rfl).elim
  · exact l
  · exact l

def rectangleSum (B : Bank Term) (u v : ℕ → Linear) (T : Tree) :=
  T.run B.prices (fun i => u (i/5) * v (i%5))

lemma merge_ok (hy : Box y) (G : Good V y B)
    {u v : ℕ → Linear} (hu : ∀ i, Paid V y w s i (u i)) (hv : ∀ i, Paid V y w t i (v i))
    (d : Disjoint s t) {T : Tree} (hc : classCheck j T = true) :
    Paid V y w (s∪t) j (rectangleSum B u v T) := by
  obtain ⟨D,h⟩ := G.choose
  unfold Paid at hu hv
  choose f hf using hu
  choose g hg using hv
  let a (x : Four ℝ) := fun i => f i x
  let c (x : Four ℝ) := fun i => g i x
  refine ⟨_,h.run hy (w := fun x => rectMass (a x) (c x))
    (v := fun i => u (i/5) * v (i%5)) ?_ T,fun x hx => ?_⟩
  · intro i
    exact (hf _).1.times hy (hg _).1
  · exact combine_classes d h.honest (fun i => (hf i).2 x hx) (fun i => (hg i).2 x hx) hc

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
    (close_classes (h.bound e hl hm hn) (hx _ k) (hv _ k) (ht _ k))

end Shannon.Adm.Partition
