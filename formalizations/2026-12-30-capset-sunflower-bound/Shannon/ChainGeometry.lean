module

public import Shannon.ChainRows
public import Shannon.FlagCut

@[expose] public section

/-!
# Two kinds of neighbors of a promoted word

In the lower rank the two uppers span the binary space. At their
last row a promotion precludes their activation. In the higher rank
the two flags have a common upper and both lowers contain the binary
space. Missing that space makes the reduced lowers agree.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


structure Below (C X Y : Flag E) : Prop where
  equal : X.1 = Y.1
  span : X.2 ⊔ Y.2 = C.1
  left : X.1 ≤ X.2
  right : Y.1 ≤ Y.2

variable {C X Y : Flag E}

omit [Finite E] in
lemma Below.cut {a : Form E} (h : Below C X Y) (hx : hit a X.1) :
    Below (Active.cut a C) (Active.cut a X) (Active.cut a Y) := by
  refine ⟨congrArg (· ⊓ a.ker) h.equal,?_,inf_le_inf_right _ h.left,inf_le_inf_right _ h.right⟩
  change (X.2 ⊓ a.ker) ⊔ (Y.2 ⊓ a.ker) = C.1 ⊓ a.ker
  rw [← h.span]
  refine le_antisymm (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right)) ?_
  obtain ⟨z,hz,ez⟩ := hit_iff.mp hx
  intro v hv
  obtain ⟨hs,hk⟩ := Submodule.mem_inf.mp hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hs
  have e : a x + a y = 0 := by rw [← map_add]; exact hk
  have same : a x = a y := add_right_cancel (e.trans (double _).symm)
  apply Submodule.mem_sup.mpr
  rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) (a y) with p|p
  · exact ⟨x,Submodule.mem_inf.mpr ⟨hx,same.trans p⟩,y,Submodule.mem_inf.mpr ⟨hy,p⟩,rfl⟩
  · have hz' : z ∈ Y.1 := h.equal ▸ hz
    refine ⟨x+z,Submodule.mem_inf.mpr ⟨X.2.add_mem hx (h.left hz),?_⟩,
      y+z,Submodule.mem_inf.mpr ⟨Y.2.add_mem hy (h.right hz'),?_⟩,?_⟩
    · rw [LinearMap.mem_ker,map_add,same,p,ez]; exact double _
    · rw [LinearMap.mem_ker,map_add,p,ez]; exact double _
    · rw [add_add_add_comm,double,add_zero]

omit [Finite E] in
theorem Below.exclude (h : Below C X Y) {A : Rows E} (hc : promote r A C)
    (hx : play r A X) (hy : play r A Y) : False := by
  induction r generalizing C X Y A with
  | zero =>
    rw [promote] at hc
    exact hc.1 (hit.mono (show hit (A 0) X.2 from hx) (h.span ▸ le_sup_left))
  | succ r ih =>
    rw [promote] at hc
    rw [play] at hx hy
    rcases hx with hx|⟨hx,hx'⟩
    · rcases hy with hy|hy
      · exact hc.1 (by rw [← h.span]; exact sup_le (miss hx) (miss hy))
      · exact hx ((hit.mono hy.1 (h.equal.symm.le)).mono h.left)
    · rcases hy with hy|hy
      · exact hy ((hx.mono h.equal.le).mono h.right)
      · exact ih (h.cut hx) hc.2 hx' hy.2

structure Above (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System (d+1) G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  dim : ∀ ⦃i⦄, i ∈ m → Module.finrank F (L i).1 = d
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i=j ∧ j=k) ∨ (j ∈ s ∧ k ∈ s ∧ (L i).1 ≤ (L j).1 ∧
      (L i).1 ≤ (L k).1 ∧ (L j).2 = (L k).2)

def blank (a : Form E) (X : Flag E) : Prop := ¬ hit a X.1

lemma Above.cut (h : Above (d+1) G L s m) (a : Form E) :
    Above d G (fun i => Active.cut a (L i)) (keep L s (front a)) (keep L m (front a)) := by
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2),
    fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,
    fun _ hi => rank_cut (kept.mp hi).2 (h.dim (kept.mp hi).1),?_⟩
  have mem {i} (hi : i ∈ keep L s (front a) ∪ keep L m (front a)) :
      i ∈ s ∪ m ∧ hit a (L i).1 := by
    simp only [Finset.mem_union,kept,front] at hi ⊢
    exact hi.elim (fun p => ⟨.inl p.1,p.2⟩) (fun p => ⟨.inr p.1,p.2⟩)
  intro i j k hi hj hk e
  obtain ⟨hj,aj⟩ := mem hj
  obtain ⟨hk,ak⟩ := mem hk
  exact (h.pair (kept.mp hi).1 hj hk e).imp_right fun ⟨j',k',p,q,f⟩ =>
    ⟨kept.mpr ⟨j',aj⟩,kept.mpr ⟨k',ak⟩,inf_le_inf_right _ p,inf_le_inf_right _ q,
      congrArg (· ⊓ a.ker) f⟩

lemma Above.matching (h : Above d G L s m) (a : Form E) :
    Marked d G (fun i => Active.cut a (L i)) (keep L s (front a)) (keep L m (blank a)) := by
  have f := h.flags.after_cut a (subset L s (front a)) (fun _ hi => (kept.mp hi).2)
  have eq {i} (hi : i ∈ keep L m (blank a)) :
      (Active.cut a (L i)).1 = (L i).1 := inf_eq_left.mpr (miss (kept.mp hi).2)
  refine ⟨f,fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,
    fun _ hi => (congrArg (fun U : Space E => Module.finrank F U) (eq hi)).trans
      (h.dim (kept.mp hi).1),?_⟩
  have mem {i} (hi : i ∈ keep L s (front a) ∪ keep L m (blank a)) : i ∈ s ∪ m :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _) hi
  have flag {i} (hi : i ∈ keep L s (front a) ∪ keep L m (blank a)) (si : i ∈ s) :
      i ∈ keep L s (front a) :=
    (Finset.mem_union.mp hi).resolve_right fun p => h.dis si (kept.mp p).1
  intro i j k hi hj hk e
  have same {z} (hz : z ∈ keep L s (front a)) (p : (L i).1 ≤ (L z).1) :
      (Active.cut a (L i)).1 = (Active.cut a (L z)).1 := by
    apply Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ p)
    exact ((congrArg (fun U : Space E => Module.finrank F U) (eq hi)).trans
      (h.dim (kept.mp hi).1)).trans (f.dims hz).2.1.symm
  rcases h.pair (kept.mp hi).1 (mem hj) (mem hk) e with a'|⟨sj,sk,p,q,g⟩
  · exact .inl a'
  have ep := same (flag hj sj) p
  exact .inr ⟨flag hj sj,flag hk sk,ep,Prod.ext (ep.symm.trans (same (flag hk sk) q))
    (congrArg (· ⊓ a.ker) g)⟩

end Shannon.Layer.Active.Chain
