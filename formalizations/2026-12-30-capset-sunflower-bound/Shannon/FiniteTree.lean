module

public import Shannon.Seven

@[expose] public section

/-!
# Quotients with several levels of blocks

A physical word may occur at more than one leaf. The certificate checks every
reading of a weak triple, including repeated words. Each leaf is independent
and all its words have the same weight. Its label specifies the path to the
leaf, so all subsequent quotient tests can be made on labels alone.
-/

noncomputable section
namespace Shannon.Target.FiniteTree
open Tensor

structure Frame (α : Type) where
  host : Graph
  letter : α → host.val.Letter
  leaves : List (ℕ × List α)
  cost : ℕ → ℝ
  weight : ∀ i xs, (i,xs) ∈ leaves → ∀ x ∈ xs, (host.val.mass (letter x) : ℝ) = cost i
  pos : ∀ i xs, (i,xs) ∈ leaves → 0 < cost i
  distinct : ∀ r ∈ leaves, r.2.Nodup
  crossing : ℕ → ℕ → ℕ → Bool
  proper : ∀ i, crossing i i i = false
  check : ∀ i j k xs ys zs, (i,xs) ∈ leaves → (j,ys) ∈ leaves → (k,zs) ∈ leaves →
    ∀ x y z, x ∈ xs → y ∈ ys → z ∈ zs → host.val.H (letter x) (letter y) (letter z) →
      crossing i j k = true ∨ (i=j ∧ j=k ∧ x=y ∧ y=z)

variable {α : Type} (F : Frame α)

/-- One occurrence of a physical word for each branch using it. -/
structure Pool (paths : List ℕ) where
  Index : Type
  [finite : Fintype Index]
  witness : Index
  tag : Index → ℕ
  word : Index → α
  tags : ∀ i, tag i ∈ paths
  listed : ∀ i, ∃ xs, (tag i,xs) ∈ F.leaves ∧ word i ∈ xs

attribute [instance] Pool.finite

variable {F} {p : List ℕ}

def Pool.graph (W : Pool F p) : Graph :=
  ⟨⟨W.Index, fun x y z => F.host.val.H (F.letter (W.word x)) (F.letter (W.word y))
    (F.letter (W.word z)), fun _ => F.host.val.diag _,
    fun x => F.host.val.mass (F.letter (W.word x))⟩,
    W.witness, by
      obtain ⟨xs,hxs,h⟩ := W.listed W.witness
      have ht := F.weight _ _ hxs _ h
      exact NNReal.coe_pos.mp (ht.symm ▸ F.pos _ _ hxs)⟩

variable {T : Graph}

def Bound (V : Global T) (F : Frame α) (p : List ℕ) (a : ℝ) : Prop :=
  ∃ W : Pool F p, a ≤ V.val W.graph

variable (V : Global T)

theorem leaf (F : Frame α) (i n : ℕ) (hn : 0 < n)
    (h : (i,n) ∈ F.leaves.map (fun r => (r.1,r.2.length))) :
    Bound V F [i] (n * F.cost i) := by
  obtain ⟨⟨j,xs⟩,hm,he⟩ := List.mem_map.mp h
  change (j,xs.length) = (i,n) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  let W : Pool F [j] :=
    { Index := Fin xs.length
      witness := ⟨0,hn⟩
      tag := fun _ => j
      word := xs.get
      tags := by simp
      listed := fun r => ⟨xs,hm,xs.get_mem r⟩ }
  have hw : IsCode W.graph.val.H (fun i : Fin xs.length => fun _ : Fin 1 => i) := by
    intro a b c h
    have hh := F.check j j j xs xs xs hm hm hm (xs.get a) (xs.get b) (xs.get c)
      (xs.get_mem a) (xs.get_mem b) (xs.get_mem c) (h 0)
    rw [F.proper] at hh
    have hx := List.nodup_iff_injective_get.mp (F.distinct (j,xs) hm)
    obtain ⟨_,_,h1,h2⟩ := hh.resolve_left (by decide)
    exact ⟨hx h1,hx h2⟩
  refine ⟨W,?_⟩
  have h := V.code_bound W.graph (by decide : 0 < 1) _ hw
  have he (a : Fin xs.length) : (W.graph.val.mass a : ℝ) = F.cost j :=
    F.weight j xs hm _ (xs.get_mem a)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, he,
    Finset.sum_const, nsmul_eq_mul] using h

variable {ι : Type} [Fintype ι] {L : ι → List ℕ}

/-- The only condition to check between the child pools involves path
numbers. The diagonal clause also handles a repeated path. -/
def Fits (crossing : ℕ → ℕ → ℕ → Bool) (M : Model ι) (L : ι → List ℕ) : Prop :=
  ∀ i j k, ∀ a ∈ L i, ∀ b ∈ L j, ∀ c ∈ L k,
    (crossing a b c = true ∨ (a = b ∧ b = c)) → M.H i j k

variable [Nonempty ι]

def join (W : ∀ i, Pool F (L i)) (hp : ∀ i, ∀ a ∈ L i, a ∈ p) : Pool F p where
  Index := (i : ι) × (W i).Index
  witness := ⟨Classical.arbitrary ι, (W _).witness⟩
  tag x := (W x.1).tag x.2
  word x := (W x.1).word x.2
  tags x := hp _ _ ((W _).tags x.2)
  listed x := (W _).listed x.2

def projection (W : ∀ i, Pool F (L i)) (hp : ∀ i, ∀ a ∈ L i, a ∈ p)
    (M : Model ι) (w : ι → ℝ) (hw : ∃ i, 0 < w i) (hf : Fits F.crossing M L) :
    Projection (join W hp).graph.val (M.graph w hw).val (fun i => (W i).graph.val) where
  map i x := ⟨i,x⟩
  projects i j k x y z h := by
    obtain ⟨xs,hi,hx⟩ := (W i).listed x
    obtain ⟨ys,hj,hy⟩ := (W j).listed y
    obtain ⟨zs,hk,hz⟩ := (W k).listed z
    apply hf i j k _ ((W i).tags x) _ ((W j).tags y) _ ((W k).tags z)
    rcases F.check _ _ _ _ _ _ hi hj hk _ _ _ hx hy hz h with hc|⟨h1,h2,_⟩
    · exact .inl hc
    · exact .inr ⟨h1,h2⟩
  within _ _ _ _ h := h
  weights _ _ := rfl

theorem node (M : Model ι) (w : ι → ℝ) (hw : ∃ i, 0 < w i)
    (hp : ∀ i, ∀ a ∈ L i, a ∈ p) (hf : Fits F.crossing M L)
    (children : ∀ i, Bound V F (L i) (w i)) : Bound V F p (M.price V w) := by
  choose W hW using children
  refine ⟨join W hp,?_⟩
  rw [M.eq V hw]
  apply V.quotient _ _ _ (projection W hp M w hw hf)
  intro i
  change ((w i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal']
  exact max_le (hW i) (V.pos _).le

variable {V}

theorem two_node (M : Model (Fin 2)) {a b : ℝ} {l r : List ℕ} (ha : 0 < a)
    (f : Fits F.crossing M ![l,r]) (hl : Bound V F l a) (hr : Bound V F r b) :
    Bound V F (l ++ r) (M.price V ![a,b]) := by
  apply node V M ![a,b] ⟨0,ha⟩ _ f
  · intro i
    fin_cases i
    · exact hl
    · exact hr
  · intro i
    fin_cases i <;> simp <;> grind

theorem three_node (M : Model (Fin 3)) {a b c : ℝ} {l r s : List ℕ} (ha : 0 < a)
    (f : Fits F.crossing M ![l,r,s]) (hl : Bound V F l a) (hr : Bound V F r b) (hs : Bound V F s c) :
    Bound V F (l ++ r ++ s) (M.price V ![a,b,c]) := by
  apply node V M ![a,b,c] ⟨0,ha⟩ _ f
  · intro i
    fin_cases i
    · exact hl
    · exact hr
    · exact hs
  · intro i
    fin_cases i <;> simp <;> grind

theorem sum_node {a b : ℝ} {l r : List ℕ} (ha : 0 < a) (hb : 0 ≤ b)
    (f : Fits F.crossing Seven.sumModel ![l,r]) (hl : Bound V F l a) (hr : Bound V F r b) :
    Bound V F (l ++ r) (a+b) := by
  obtain ⟨W,h⟩ := two_node Seven.sumModel ha f hl hr
  exact ⟨W,(Seven.sum_lower V a b ha hb).trans h⟩

theorem finish {a : ℝ} (h : Bound V F p a) : a ≤ V.val F.host := by
  obtain ⟨W,hW⟩ := h
  let r : Weighted.Reading W.graph.val F.host.val :=
    { word := fun x => F.letter (W.word x)
      projects := fun _ _ _ h => h
      weights := fun _ => rfl }
  exact hW.trans (V.transport _ _ r)

end Shannon.Target.FiniteTree
