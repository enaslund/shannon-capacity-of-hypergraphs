module

public import Shannon.ReturnColor

@[expose] public section

/-!
# A mean price at rank zero
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {x : β → Prop} {f : β → E} {r : Form E} {c q v p l : ℝ}
    {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}


lemma Pack.leaf (h : Pack 0 G L s m t x f r) (hw : ∀ i, 0 ≤ w i) (hl : Leaf.Line V c)
    (a : Form E) :
    (∑ i ∈ keep L s (active a), w i) + c * (∑ i ∈ keep L t (front a), w i) ≤
      cost V G w (total L s m t a) := by
  let A := keep L s (active a)
  let B := keep L t (front a)
  let D := cells L s t a
  let p := color t x f a
  let u (j : Fin 4) := D.filter fun i => p i = j
  let v (j : Fin 4) := ∑ i ∈ u j, w i
  have hv (j) : 0 ≤ v j := Finset.sum_nonneg fun _ _ => hw _
  have price : Leaf.alphabet.price V v ≤ cost V G w D := by
    apply quotient V _ _ _ D u v hw (fun _ => Finset.filter_subset _ _)
    · intro i j k b y z hb hy hz e
      obtain ⟨hb',rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hy',rfl⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz',rfl⟩ := Finset.mem_filter.mp hz
      rcases h.paint hb' hy' hz' e with ⟨rfl,rfl⟩|e
      · exact Leaf.alphabet.diag _
      · exact e.1
    · intro j
      unfold v
      rw [← Finset.sum_coe_sort]
      apply Layer.free V (block G _) (fun i => w i.val) (fun _ => hw _)
      intro i k l e
      obtain ⟨hi,pi⟩ := Finset.mem_filter.mp i.property
      obtain ⟨hk,pk⟩ := Finset.mem_filter.mp k.property
      obtain ⟨hl,pl⟩ := Finset.mem_filter.mp l.property
      rcases h.paint hi hk hl e with ⟨b,d⟩|e'
      · exact ⟨Subtype.ext b,Subtype.ext d⟩
      exact (e'.2 ⟨pi.trans pk.symm,pk.trans pl.symm⟩).elim
  have dis : Disjoint A B :=
    h.dis.mono ((subset _ _ _).trans Finset.subset_union_left) (subset _ _ _)
  have sum : ∑ j, v j = (∑ i ∈ A, w i) + ∑ i ∈ B, w i := by
    unfold v u
    rw [Finset.sum_fiberwise]
    exact Finset.sum_union dis
  have e : u 3 = B := by
    ext i
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hi,hp⟩
      rcases Finset.mem_union.mp hi with q|q
      · have ni := Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1)
        simp only [p,color,ite_eq_right ni] at hp
        split at hp <;> first | contradiction | split at hp <;> contradiction
      exact q
    · exact fun hi => ⟨Finset.mem_union_right _ hi,by simp [p,color,(kept.mp hi).1]⟩
  have last : v 3 = ∑ i ∈ B, w i := by unfold v; rw [e]
  have first : v 0 + v 1 + v 2 = ∑ i ∈ A, w i := by
    simp [Fin.sum_univ_succ] at sum
    linarith only [last,sum]
  have q := hl _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3)
  rw [show ![v 0,v 1,v 2,v 3] = v by funext j; fin_cases j <;> rfl,first,last] at q
  exact q.trans (price.trans (cost_mono _ _ _
    (Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _))))

lemma Bound.initial (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (hl : Leaf.Line V c) : Bound E n V 0 (1/2) (c/2) := by
  intro β G L s m t x f r w h _ hw
  refine le_trans ?_ (mean_le fun a => h.leaf hw hl a)
  rw [Finset.expect_add_distrib,← Finset.mul_expect,
    mass_mean w L s active (fun _ hi => prob_hit (h.base.flags.dims hi).2.2),
    mass_mean w L t front (fun _ hi => prob_hit (h.dim hi))]
  exact le_of_eq (by ring)

end Shannon.Layer.Active.Return
