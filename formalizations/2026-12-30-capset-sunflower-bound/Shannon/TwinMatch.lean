module

public import Shannon.TwinCut

@[expose] public section

/-!
# Alignment after the two insertions
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


def survivors (L : β → Flag E) (s : Finset β) (a b : Form E) :=
  keep (fun i => cut a (L i)) (keep L s (front a)) (front b)

lemma after_one (h : Above d G L s m) (a : Form E) :
    Linked d G (fun i => cut a (L i)) (keep L s (front a)) m := by
  have ds {i} (hi : i ∈ keep L s (front a)) := h.dis (kept.mp hi).1
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2),fun _ => ds,?_⟩
  have sub : keep L s (front a) ∪ m ⊆ s ∪ m := Finset.union_subset_union_left (subset _ _ _)
  have mem {i} (hi : i ∈ keep L s (front a) ∪ m) (si : i ∈ s) : i ∈ keep L s (front a) :=
    (Finset.mem_union.mp hi).resolve_right (h.dis si)
  intro i j k hi hj hk e
  exact (h.pair hi (sub hj) (sub hk) e).imp_right fun ⟨sj,sk,r,_,eq⟩ =>
    ⟨mem hj sj,mem hk sk,inf_le_inf_right _ r,congrArg (· ⊓ a.ker) eq⟩

lemma after_two (h : Above (d+1) G L s m) (a b : Form E) :
    Marked d G (fun i => cut b (cut a (L i))) (survivors L s a b) (keep L m (one a b)) := by
  have f := (after_one h a).flags.after_cut b
    (subset (fun i => cut a (L i)) (keep L s (front a)) (front b)) (fun _ hi => (kept.mp hi).2)
  have fs : survivors L s a b ⊆ s := (subset _ _ _).trans (subset _ _ _)
  have dim {i} (hi : i ∈ keep L m (one a b)) :=
    one.dim (kept.mp hi).2 (h.dim (kept.mp hi).1)
  refine ⟨f,fun _ hi hj => h.dis (fs hi) (kept.mp hj).1,fun _ => dim,?_⟩
  have sub : survivors L s a b ∪ keep L m (one a b) ⊆ s ∪ m :=
    Finset.union_subset_union fs (subset _ _ _)
  have mem {i} (hi : i ∈ survivors L s a b ∪ keep L m (one a b)) (si : i ∈ s) :
      i ∈ survivors L s a b :=
    (Finset.mem_union.mp hi).resolve_right fun hm => h.dis si (kept.mp hm).1
  intro i j k hi hj hk e
  have same {z} (hz : z ∈ survivors L s a b) (p : (L i).1 ≤ (L z).1) :
      (cut b (cut a (L i))).1 = (cut b (cut a (L z))).1 :=
    Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ (inf_le_inf_right _ p))
      ((dim hi).trans (f.dims hz).2.1.symm)
  rcases h.pair (kept.mp hi).1 (sub hj) (sub hk) e with y|⟨sj,sk,p,q,g⟩
  · exact .inl y
  have ep := same (mem hj sj) p
  exact .inr ⟨mem hj sj,mem hk sk,ep,Prod.ext (ep.symm.trans (same (mem hk sk) q))
    (congrArg (fun x => (x ⊓ a.ker) ⊓ b.ker) g)⟩

end Shannon.Layer.Active.Chain.Twin
