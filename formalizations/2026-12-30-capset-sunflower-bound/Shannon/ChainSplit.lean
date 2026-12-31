module

public import Shannon.ChainGeometry
public import Shannon.UpperLayers

@[expose] public section

/-!
# Separating a missed upper from a successful cut

When the binary space was hit, every incident pair belongs to the
successful part. At the one row where the binary space was missed a
pair can instead lie in the missed part. Using that part as the doubled
letter of the ordered gate then preserves all readings.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


structure Link (L : β → Flag E) (i j k : β) : Prop where
  sub : (L i).1 ≤ (L j).1
  eq : (L j).2 = (L k).2

structure Linked (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System d G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i=j ∧ j=k) ∨ (j ∈ s ∧ k ∈ s ∧ Link L i j k)

lemma Above.links (h : Above d G L s m) : Linked (d+1) G L s m :=
  ⟨h.flags,h.dis,fun _ _ _ hi hj hk e => (h.pair hi hj hk e).imp_right
    fun ⟨x,y,p,_,q⟩ => ⟨x,y,p,q⟩⟩

lemma links (h : Marked d G L s m) : Linked d G L s m :=
  ⟨h.flags,h.dis,fun _ _ _ hi hj hk e => (h.pair hi hj hk e).imp_right
    fun ⟨x,y,p,q⟩ => ⟨x,y,p.le,congrArg Prod.snd q⟩⟩

private lemma no_cross (h : System d G L s)
    {a : Form E} {i j k : β} (e : G.H i j k)
    (hi : i ∈ keep L s (missed a)) (hj : j ∈ keep L s (front a))
    (hk : k ∈ keep L s (front a) ∨ k ∈ keep L s (missed a)) : False := by
  have dis {i} (p : i ∈ keep L s (front a)) (q : i ∈ keep L s (missed a)) : False :=
    (kept.mp q).2 ((show hit a (L i).1 from (kept.mp p).2).mono (h.dims (kept.mp p).1).1)
  exact (h.separate e (.inr hi) (.inl hj) hk).elim (fun p => dis p.1 hi)
    (fun p => dis hj p.2.1)

lemma Linked.attach (h : Linked d G L s m) (g : Symm G) {a : Form E}
    (ht : t ⊆ keep L s (front a)) (hu : u ⊆ m) :
    Attached G L (keep L s (missed a)) (t ∪ u) := by
  let Y := keep L s (missed a)
  have ds {i} (p : i ∈ Y) (q : i ∈ m) := h.dis (kept.mp p).1 q
  have sub : Y ∪ (t ∪ u) ⊆ s ∪ m :=
    Finset.union_subset ((subset _ _ _).trans Finset.subset_union_left)
      (Finset.union_subset_union (ht.trans (subset _ _ _)) hu)
  have link {i j k} (p : i ∈ Y) (q : j ∈ u) (r : k ∈ Y ∪ (t ∪ u)) (e : G.H i j k) :
      k ∈ Y ∧ (L i).2 = (L k).2 := by
    rcases h.pair (hu q) (Finset.mem_union_left _ (kept.mp p).1) (sub r) (.inl (g.swap e)) with
      ⟨rfl,rfl⟩|⟨_,sk,l⟩
    · exact (ds p (hu q)).elim
    exact ⟨kept.mpr ⟨sk,by unfold missed; rw [← l.eq]; exact (kept.mp p).2⟩,l.eq⟩
  have di {i} (p : i ∈ Y) (q : i ∈ t) :=
    no_cross h.flags (G.diag i) p (ht q) (.inl (ht q))
  refine ⟨Finset.disjoint_left.mpr (fun i hi hj =>
    (Finset.mem_union.mp hj).elim (di hi) (fun q => ds hi (hu q))),?_⟩
  intro i j k hi hj hk e
  rcases Finset.mem_union.mp hj with q|q
  swap
  · exact link hi q hk e
  exfalso
  rcases Finset.mem_union.mp hk with r|r
  · exact no_cross h.flags e hi (ht q) (.inr r)
  rcases Finset.mem_union.mp r with r|r
  · exact no_cross h.flags e hi (ht q) (.inl (ht r))
  exact di (link hi r (Finset.mem_union_right _ hj) (g.swap (g.rot (g.rot e)))).1 q

def Flat (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (k : ℕ) (V : Global cap) (d : ℕ) (u : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → Scope (some k) G L s → (∀ i, 0 ≤ w i) →
    u * (∑ i ∈ s, w i) ≤ cost V G w s

variable {k : ℕ} {D : ℝ}

lemma Flat.lift (h : Flat E k V d (D/den d)) : Flat E k V (d+1) (D/den (d+1)) := by
  intro β G L s w f p hw
  have g := (p k rfl).1
  have pay (s : Finset β) (f : System (d+1) G L s) (p : Scope (some k) G L s)
      (q : ℝ) (hq : q < D) : q/den (d+1) * (∑ i ∈ s, w i) ≤ cost V G w s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
    by_cases hp : 0 < ∑ i ∈ s, w i
    swap
    · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero]
      exact cost_nonneg _ _ _ _
    obtain ⟨a,dy,ha⟩ := f.row hp hq
    have dx := subset L s (front a)
    have hit' : ∀ ⦃i⦄, i ∈ keep L s (front a) → hit a (L i).1 := fun _ hi => (kept.mp hi).2
    have x := h (f.after_cut a dx hit') (p.front f a dx hit') hw
    have y := ih _ dy (f.sub dy.1) (p.sub dy.1)
    refine ha.trans ((add_le_add x y).trans (sum_cost V hw dx dy.1 g ?_ ?_))
    · exact fun _ _ _ hi hj hk e => no_cross f (g.rot (g.rot e)) hk hi (.inl hj)
    · exact fun _ _ _ hi hj hk e => no_cross f (g.rot e) hj hk (.inr hi)
  by_cases hp : 0 < ∑ i ∈ s, w i
  swap
  · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero]
    exact cost_nonneg _ _ _ _
  rw [← le_div_iff₀ hp,div_le_iff₀ (den_pos _)]
  by_contra! bad
  obtain ⟨q,hq,hq'⟩ := exists_between bad
  have v := pay _ f p q hq'
  rw [← le_div_iff₀ hp,div_le_iff₀ (den_pos _)] at v
  exact (not_lt.mpr v) hq

lemma Linked.split (V : Global cap) (h : Linked d G L s m) (p : Scope (some k) G L s) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    {a : Form E} (ht : t ⊆ keep L s (front a)) (hu : u ⊆ m) {b : ℝ}
    (allow : b = (slope V / 2) / den d ∨ (Flat E k V d b ∧ ∀ ⦃i⦄, i ∈ u → hit a (L i).1)) :
    cost V G w (t ∪ u) + b * (∑ i ∈ keep L s (missed a), w i) ≤
      cost V G w (keep L s (missed a) ∪ (t ∪ u)) := by
  have f := h.flags.sub (subset L s (missed a))
  have sub := p.sub (subset L s (missed a))
  have p := h.attach g ht hu
  rcases allow with rfl|⟨val,r⟩
  · exact p.charge V g hw f
  refine (add_le_add le_rfl (val f sub hw)).trans
    (sum_cost V hw Finset.subset_union_right Finset.subset_union_left g ?_ ?_)
  · intro i j k hi hj hk e
    have b := p.pair hk hi (Finset.mem_union_right _ hj) (g.rot (g.rot e))
    exact Finset.disjoint_left.mp p.dis b.1 hj
  · intro i j k hi hj hk e
    rcases Finset.mem_union.mp hk with x|x
    · exact no_cross h.flags (g.rot e) hj (ht x) (.inr hi)
    rcases h.pair (hu x) (Finset.mem_union_left _ (kept.mp hi).1)
      (Finset.mem_union_left _ (kept.mp hj).1) (.inl (g.rot (g.rot e))) with ⟨rfl,rfl⟩|⟨si,_,l⟩
    · exact h.dis (kept.mp hi).1 (hu x)
    exact (kept.mp hi).2 ((r x).mono (l.sub.trans (h.flags.dims si).1))

end Shannon.Layer.Active.Chain
