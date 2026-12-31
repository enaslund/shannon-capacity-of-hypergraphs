module

public import Shannon.ReturnPack

@[expose] public section

/-!
# Two separated classes in the presence of returning letters
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a b r : Form E} {x : β → Prop} {f : β → E} {c y z u : Finset β}

lemma Pack.split (V : Global cap) (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i)
    (hc : c ⊆ s) (hy : y ⊆ s) (hz : z ⊆ m) (hu : u ⊆ t)
    (dis : ∀ ⦃i⦄, i ∈ c → i ∈ y → False)
    (no : ∀ ⦃i j k⦄, i ∈ c → j ∈ y → k ∈ c ∨ k ∈ y → Edge (L i) (L j) (L k) → False)
    (sep : ∀ ⦃i j⦄, i ∈ c → j ∈ z → (L i).1 ≠ (L j).1)
    (extra : ∀ ⦃i j k⦄, i ∈ u → Link L s t x f r i j k →
      (j ∈ c → k ∈ c ∨ k ∈ y → False) ∧
      (k ∈ c → j ∈ c ∨ j ∈ y ∨ j ∈ u → False)) :
    cost V G w c + cost V G w (y ∪ z ∪ u) ≤ cost V G w (c ∪ (y ∪ z ∪ u)) := by
  let D := c ∪ (y ∪ z ∪ u)
  have d : D ⊆ s ∪ m ∪ t :=
    Finset.union_subset (hc.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.union_subset_union (Finset.union_subset_union hy hz) hu)
  have f₁ {i} (hi : i ∈ D) (si : i ∈ s) : i ∈ c ∨ i ∈ y := by
    rcases Finset.mem_union.mp hi with p|p
    · exact .inl p
    exact .inr ((Finset.mem_union.mp ((Finset.mem_union.mp p).resolve_right
      (fun q => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ si) (hu q)))).resolve_right
      fun q => h.base.dis si (hz q))
  have f₂ {i} (hi : i ∈ D) (ti : i ∈ t) : i ∈ u := by
    have ne := fun p => Finset.disjoint_left.mp h.dis p ti
    exact (Finset.mem_union.mp ((Finset.mem_union.mp hi).resolve_left
      (fun p => ne (Finset.mem_union_left _ (hc p))))).resolve_left fun p =>
        ne (Finset.union_subset_union hy hz p)
  have ext {i j k} (hi : i ∈ u) (hj : j ∈ D) (hk : k ∈ D) (e : G.H i j k) :
      j ∈ c → False := by
    intro q
    rcases h.edge (hu hi) (d hj) (d hk) e with ⟨rfl,rfl⟩|p|p
    · exact Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (hc q)) (hu hi)
    · apply (extra hi p).1 q
      cases p with
      | tm tj => exact (Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (hc q)) tj).elim
      | _ => apply f₁ hk; assumption
    · apply (extra hi p).2 q
      cases p with
      | xx sk | xz sk => exact (f₁ hk sk).imp_right .inl
      | tz tk | tm tk => exact .inr (.inr (f₂ hk tk))
  have internal {i j k} (hi : i ∈ c) (hj : j ∈ z) (hk : k ∈ s ∪ m)
      (e : G.H i j k) : False := by
    rcases h.base.pair (hz hj) (Finset.mem_union_left _ (hc hi)) hk (.inl (h.symm.swap e))
      with ⟨rfl,rfl⟩|⟨_,_,eq,_⟩
    · exact h.base.dis (hc hi) (hz hj)
    exact sep hi hj eq.symm
  have mixed {i j k} (hi : i ∈ c) (hj : j ∈ y ∪ z ∪ u) (hk : k ∈ D) (e : G.H i j k) :
      False := by
    have ci : i ∈ D := Finset.mem_union_left _ hi
    have cj : j ∈ D := Finset.mem_union_right _ hj
    have rot := h.symm.rot (h.symm.rot e)
    rcases Finset.mem_union.mp (d hk) with nk|tk
    case inr => exact ext (f₂ hk tk) ci cj rot hi
    rcases Finset.mem_union.mp hj with p|p
    case inr => exact ext p ci hk (h.symm.swap e) hi
    rcases Finset.mem_union.mp p with pj|zj
    case inr => exact internal hi zj nk e
    rcases Finset.mem_union.mp nk with sk|mk
    case inr =>
      have zk : k ∈ z := by
        rcases Finset.mem_union.mp hk with y|y
        · exact (h.base.dis (hc y) mk).elim
        rcases Finset.mem_union.mp y with y|y
        · exact (Finset.mem_union.mp y).resolve_left fun v => h.base.dis (hy v) mk
        exact (Finset.disjoint_left.mp h.dis (Finset.mem_union_right _ mk) (hu y)).elim
      exact internal hi zk (Finset.mem_union_left _ (hy pj)) (h.symm.swap rot)
    rcases h.base.flags.edges (hc hi) (hy pj) sk e with ⟨rfl,rfl⟩|q|q
    · exact dis hi pj
    · exact no hi pj (f₁ hk sk) q
    rcases f₁ hk sk with v|v
    · exact no v pj (.inl hi) q.rotate
    · exact no hi v (.inr pj) q
  exact sum_cost V hw Finset.subset_union_left Finset.subset_union_right h.symm
    (fun _ _ _ hi hj hk e => mixed hj hk (Finset.mem_union_left _ hi) (h.symm.rot e))
    (fun _ _ _ hi hj hk e => mixed hk hi (Finset.mem_union_right _ hj) (h.symm.rot (h.symm.rot e)))

variable (r a b : Form E) (χ : Space E → Prop)

def run (r a b : Form E) (X : Flag E) := Ride r a b X.1

def rise (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop) :=
  cost V G w (highPiece L s m a b ∪ keep L t (run r a b)) +
    cost V G w (keep L s (Low a b χ))

lemma Pack.arm (V : Global cap) (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    rise V G w L s m t r a b χ ≤
      cost V G w (placed L s m a b χ 1 ∪ keep L t (run r a b)) := by
  rw [rise,add_comm]
  refine (h.split V hw (subset _ _ _) (subset _ _ _) (subset _ _ _) (subset _ _ _)
    ?_ ?_ ?_ ?_).trans (cost_mono _ _ _ ?_)
  · intro i hi hi'
    exact (kept.mp hi).2.1 ((kept.mp hi').2.1.mono (h.base.flags.dims (kept.mp hi).1).1)
  · intro i j k hi hj _ e
    exact (kept.mp hi).2.1 ((kept.mp hj).2.1.mono e.next)
  · intro i j hi hj eq
    have ha : hit a (L i).1 := eq.symm ▸ (kept.mp hj).2.1
    exact (kept.mp hi).2.1 (ha.mono (h.base.flags.dims (kept.mp hi).1).1)
  · intro i j k hi p
    have v : Ride r a b (L i).1 := (kept.mp hi).2
    have low {i} (q : i ∈ keep L s (Low a b χ)) : Low a b χ (L i) := (kept.mp q).2
    have arm {i} (q : i ∈ keep L s (Low a b χ) ∨ i ∈ keep L s (High a b)) :
        Arm a b χ (L i) := q.symm.imp (fun e => (kept.mp e).2) (fun e => (kept.mp e).2)
    have out {i} (si : i ∈ s) (q : i ∈ keep L t (run r a b)) :=
      Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ si) (kept.mp q).1
    cases p with
    | xx sj sk _ _ e u =>
      have y : hit a (L k).2 := u.symm ▸ v.1.mono inf_le_left
      refine ⟨fun q z => ?_,fun q _ => (low q).1 y⟩
      have w := (arm z).resolve_right (fun w => w.1 y)
      exact (low q).1 ((show hit a (L j).1 from e.symm ▸ w.1).mono (h.base.flags.dims sj).1)
    | xz sj sk _ _ p =>
      refine ⟨fun q z => ?_,fun q z => ?_⟩
      · exact (low q).1 ((p.arm v (.inr (low q)) (arm z)).1.1.mono (h.base.flags.dims sj).1)
      · have f := arm (z.imp_right (fun g => g.resolve_right (out sj)))
        exact (low q).1 ((p.arm v f (.inr (low q))).2.1.mono (h.base.flags.dims sk).1)
    | tz tj sk _ _ e =>
      exact ⟨fun q _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1) tj,
        fun q _ => (low q).1 ((show hit a (L k).1 from e.symm ▸ v.1).mono (h.base.flags.dims sk).1)⟩
    | tm tj sk =>
      exact ⟨fun q _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1) tj,
        fun q _ => sk (kept.mp q).1⟩
  · intro i hi
    simp only [placed,Finset.mem_union,kept] at hi ⊢
    rcases hi with ⟨p,q⟩|((⟨p,q⟩|p)|p)
    · exact .inl (.inl ⟨p,.inr q,by simp⟩)
    · exact .inl (.inl ⟨p,.inl q,by simp⟩)
    · exact .inl (.inr p)
    · exact .inr p

end Shannon.Layer.Active.Return
