module

public import Shannon.Target
public import Shannon.Ternary

@[expose] public section

/-!
# The seven-coordinate ternary input

An occurrence remembers its path and its physical word. Disjoint sums below
are sums of occurrence types, so the same physical word can occur in several
blocks. The projection of each triple uses the all-label check at its first
separation, even when all three physical words agree.
-/

noncomputable section
namespace Shannon.Target
open Tensor
namespace Seven

open Ternary

/-- A collection of occurrences, each certified to have a listed path. -/
structure Pool (paths : List ℕ) where
  Index : Type
  [finite : Fintype Index]
  witness : Index
  tag : Index → ℕ
  word : Index → Word
  tags : ∀ i, tag i ∈ paths
  listed : ∀ i, ∃ xs, (tag i,xs) ∈ leaves ∧ word i ∈ xs

attribute [instance] Pool.finite

variable {p : List ℕ}

def Pool.graph (W : Pool p) : Graph :=
  ⟨⟨W.Index, fun x y z => ∀ l, C3 (digit (W.word x) l)
      (digit (W.word y) l) (digit (W.word z) l),
    fun _ _ => C3_diag _,fun _ => 1⟩, W.witness, zero_lt_one⟩

def Bound (V : Global cap) (p : List ℕ) (a : ℝ) : Prop :=
  ∃ W : Pool p, a ≤ V.val W.graph

variable (V : Global cap)

theorem leaf (i n : ℕ) (hn : 0 < n)
    (h : (i,n) ∈ leaves.map (fun r => (r.1,r.2.length))) : Bound V [i] n := by
  obtain ⟨⟨j,xs⟩,hm,he⟩ := List.mem_map.mp h
  change (j,xs.length) = (i,n) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  let W : Pool [j] :=
    { Index := Fin xs.length
      witness := ⟨0,hn⟩
      tag := fun _ => j
      word := xs.get
      tags := by simp
      listed := fun r => ⟨xs,hm,xs.get_mem r⟩ }
  have hw : IsCode W.graph.val.H (fun i : Fin xs.length => fun _ : Fin 1 => i) := by
    intro a b c h
    have hh := check j j j xs xs xs hm hm hm (xs.get a) (xs.get b) (xs.get c)
      (xs.get_mem a) (xs.get_mem b) (xs.get_mem c) (h 0)
    have no : crossing j j j = false := by
      unfold crossing
      cases path j with
      | mk a rest => rcases rest with ⟨b,c,d⟩; simp
    rw [no] at hh
    have hx : Function.Injective xs.get := List.nodup_iff_injective_get.mp (distinct (j,xs) hm)
    obtain ⟨_,_,h1,h2⟩ := hh.resolve_left (by decide)
    exact ⟨hx h1,hx h2⟩
  refine ⟨W,?_⟩
  have h := V.code_bound W.graph (by decide : 0 < 1) _ hw
  simpa [Pool.graph] using h

variable {ι : Type} [Fintype ι] {L : ι → List ℕ}

/-- The only condition to check between the child pools involves path
numbers. The diagonal clause also handles a repeated path. -/
def Fits (M : Model ι) (L : ι → List ℕ) : Prop :=
  ∀ i j k, ∀ a ∈ L i, ∀ b ∈ L j, ∀ c ∈ L k,
    (crossing a b c = true ∨ (a = b ∧ b = c)) → M.H i j k

variable [Nonempty ι]

def join (W : ∀ i, Pool (L i)) (hp : ∀ i, ∀ a ∈ L i, a ∈ p) : Pool p where
  Index := (i : ι) × (W i).Index
  witness := ⟨Classical.arbitrary ι, (W _).witness⟩
  tag x := (W x.1).tag x.2
  word x := (W x.1).word x.2
  tags x := hp _ _ ((W _).tags x.2)
  listed x := (W _).listed x.2

def projection (W : ∀ i, Pool (L i)) (hp : ∀ i, ∀ a ∈ L i, a ∈ p)
    (M : Model ι) (w : ι → ℝ) (hw : ∃ i, 0 < w i) (hf : Fits M L) :
    Projection (join W hp).graph.val (M.graph w hw).val (fun i => (W i).graph.val) where
  map i x := ⟨i,x⟩
  projects i j k x y z h := by
    obtain ⟨xs,hi,hx⟩ := (W i).listed x
    obtain ⟨ys,hj,hy⟩ := (W j).listed y
    obtain ⟨zs,hk,hz⟩ := (W k).listed z
    apply hf i j k _ ((W i).tags x) _ ((W j).tags y) _ ((W k).tags z)
    rcases check _ _ _ _ _ _ hi hj hk _ _ _ hx hy hz h with hc|⟨h1,h2,_⟩
    · exact .inl hc
    · exact .inr ⟨h1,h2⟩
  within _ _ _ _ h := h
  weights _ _ := rfl

theorem node (M : Model ι) (w : ι → ℝ) (hw : ∃ i, 0 < w i)
    (hp : ∀ i, ∀ a ∈ L i, a ∈ p) (hf : Fits M L)
    (children : ∀ i, Bound V (L i) (w i)) : Bound V p (M.price V w) := by
  choose W hW using children
  refine ⟨join W hp,?_⟩
  rw [M.eq V hw]
  apply V.quotient _ _ _ (projection W hp M w hw hf)
  intro i
  change ((w i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal']
  exact max_le (hW i) (V.pos _).le

def sumModel : Model (Fin 2) := ⟨fun i j k => i = j ∧ j = k, fun _ => ⟨rfl,rfl⟩⟩

theorem sum_lower (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    a+b ≤ sumModel.price V ![a,b] := by
  let G := sumModel.graph ![a,b] ⟨0,ha⟩
  have hw : IsCode G.val.H (fun i : Fin 2 => fun _ : Fin 1 => i) := fun _ _ _ h => h 0
  rw [sumModel.eq V ⟨0,ha⟩]
  simpa [G,Model.graph,Fin.sum_univ_two,max_eq_left ha.le,max_eq_left hb]
    using V.code_bound G (by decide : 0 < 1) _ hw

variable {V}

theorem two_node (M : Model (Fin 2)) {a b : ℝ} {l r : List ℕ} (ha : 0 < a)
    (f : Fits M ![l,r]) (hl : Bound V l a) (hr : Bound V r b) :
    Bound V (l ++ r) (M.price V ![a,b]) := by
  apply node V M ![a,b] ⟨0,ha⟩ _ f
  · intro i
    fin_cases i
    · exact hl
    · exact hr
  · intro i
    fin_cases i <;> simp <;> grind

theorem three_node (M : Model (Fin 3)) {a b c : ℝ} {l r s : List ℕ} (ha : 0 < a)
    (f : Fits M ![l,r,s]) (hl : Bound V l a) (hr : Bound V r b) (hs : Bound V s c) :
    Bound V (l ++ r ++ s) (M.price V ![a,b,c]) := by
  apply node V M ![a,b,c] ⟨0,ha⟩ _ f
  · intro i
    fin_cases i
    · exact hl
    · exact hr
    · exact hs
  · intro i
    fin_cases i <;> simp <;> grind

theorem sum_node {a b : ℝ} {l r : List ℕ} (ha : 0 < a) (hb : 0 ≤ b)
    (f : Fits sumModel ![l,r]) (hl : Bound V l a) (hr : Bound V r b) :
    Bound V (l ++ r) (a+b) := by
  obtain ⟨W,h⟩ := two_node sumModel ha f hl hr
  exact ⟨W,(sum_lower V a b ha hb).trans h⟩

def branch (i : ℕ) := [10*i, 100*i+10, 100*i+11, 100*i+12]

theorem branch_bound (i a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ t ∈ [(10*i,a),(100*i+10,b),(100*i+11,b),(100*i+12,c)],
      t ∈ leaves.map (fun r => (r.1,r.2.length)))
    (f : Fits ternary ![[100*i+10],[100*i+11],[100*i+12]])
    (g : Fits sumModel ![[10*i],[100*i+10,100*i+11,100*i+12]]) :
    Bound V (branch i) (a + K V b b c) := by
  have hl := leaf V (10*i) a ha (h _ (by simp))
  have h0 := leaf V (100*i+10) b hb (h _ (by simp))
  have h1 := leaf V (100*i+11) b hb (h _ (by simp))
  have h2 := leaf V (100*i+12) c hc (h _ (by simp))
  have hk := three_node ternary (by positivity : 0 < (b:ℝ)) f h0 h1 h2
  exact sum_node (by positivity : 0 < (a:ℝ)) (ternary.nonneg V ![b,b,c]) g hl hk

set_option maxHeartbeats 1000000 in
theorem ordinary_left (V : Global cap) : Bound V (branch 10) (u V) := by
  have h := branch_bound (V := V) 10 64 64 8 (by decide) (by decide) (by decide)
    (by rw [Ternary.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits sumModel; decide +kernel)
  norm_num at h
  exact h

theorem ordinary_right (V : Global cap) : Bound V (branch 20) (u V) := by
  have h := branch_bound (V := V) 20 64 64 8 (by decide) (by decide) (by decide)
    (by rw [Ternary.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits sumModel; decide +kernel)
  norm_num at h
  exact h

theorem marked_left (V : Global cap) :
    Bound V (branch 11) (80 + K V 40 40 6) := by
  have h := branch_bound (V := V) 11 80 40 6 (by decide) (by decide) (by decide)
    (by rw [Ternary.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits sumModel; decide +kernel)
  norm_num at h
  exact h

theorem marked_right (V : Global cap) :
    Bound V (branch 21) (120 + K V 20 20 2) := by
  have h := branch_bound (V := V) 21 120 20 2 (by decide) (by decide) (by decide)
    (by rw [Ternary.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits sumModel; decide +kernel)
  norm_num at h
  exact h

theorem left (V : Global cap) :
    Bound V (branch 10 ++ branch 11) (S V (u V) (80 + K V 40 40 6)) := by
  have hu : 0 < u V := lt_of_lt_of_le (by norm_num) (ordinary_bounds V).1
  exact two_node ordered hu (by unfold Fits ordered S2; decide +kernel)
    (ordinary_left V) (marked_left V)

theorem right (V : Global cap) :
    Bound V (branch 20 ++ branch 21) (S V (u V) (120 + K V 20 20 2)) := by
  have hu : 0 < u V := lt_of_lt_of_le (by norm_num) (ordinary_bounds V).1
  exact two_node ordered hu (by unfold Fits ordered S2; decide +kernel)
    (ordinary_right V) (marked_right V)

set_option maxHeartbeats 3000000 in
theorem root (V : Global cap) :
    Bound V ([0] ++ (branch 10 ++ branch 11) ++ (branch 20 ++ branch 21))
      (A V 12 (S V (u V) (80 + K V 40 40 6)) (S V (u V) (120 + K V 20 20 2))) := by
  have h := leaf V 0 12 (by decide) (by rw [Ternary.sizes]; decide +kernel)
  norm_num at h
  exact three_node signed (by norm_num : (0:ℝ)<12)
    (by unfold Fits signed Ak; decide +kernel) h (left V) (right V)

def power (n : ℕ) : Graph :=
  ⟨⟨Fin n → Fin 3, fun x y z => ∀ i, C3 (x i) (y i) (z i),
    fun _ _ => C3_diag _, fun _ => 1⟩, fun _ => 0, zero_lt_one⟩

private def first (n : ℕ) :
    Weighted.Reading (power (n+1)).val (Signed.product (power n) cap).val where
  word x := (fun i : Fin n => x i.succ, x 0)
  projects x y z h := by
    intro i
    refine Fin.cases h.2 (fun j => h.1 j) i
  weights x := by
    change 1 * (cap.val.mass (x 0)) = 1
    have he : ∀ i : Fin 3, cap.val.mass i = 1 := by
      intro i
      fin_cases i <;> simp [cap, Model.graph]
    rw [he, one_mul]

theorem power_bound (V : Global cap) (n : ℕ) :
    V.val (power n) ≤ capacity C3 ^ n := by
  induction n with
  | zero =>
    refine (V.bounds _).2.trans ?_
    change (∑ _ : Fin 0 → Fin 3, (1:ℝ)) ≤ _
    simp
  | succ n ih =>
    refine (V.transport _ _ (first n)).trans ?_
    rw [V.multiply (power n) cap _ rfl, pow_succ, exact_cap V]
    exact mul_le_mul_of_nonneg_right ih ((V.pos cap).le.trans_eq (exact_cap V))

theorem fits_power {a : ℝ} (h : Bound V p a) : a ≤ capacity C3 ^ 7 := by
  obtain ⟨W,hW⟩ := h
  let r : Weighted.Reading W.graph.val (power 7).val :=
    { word := fun x => digit (W.word x)
      projects := fun _ _ _ h => h
      weights := fun _ => rfl }
  exact hW.trans ((V.transport _ _ r).trans (power_bound V 7))

end Seven

/-- The full asymmetric seven-coordinate quotient. Both ordinary
branches use the same value, while the six and two rare words have
different weights in the two marked branches. -/
theorem seven (V : Global cap) :
    A V 12 (S V (u V) (80 + K V 40 40 6))
      (S V (u V) (120 + K V 20 20 2)) ≤ capacity C3 ^ 7 :=
  Seven.fits_power (Seven.root V)

end Shannon.Target
