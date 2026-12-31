module

public import Shannon.ReturnProject

@[expose] public section

/-!
# A common selector on the two kinds of ordinary flags
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {x : β → Prop} {f : β → E}

def prices (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop) : Fin 3 → ℝ :=
  ![(∑ i ∈ keep L s (center a b χ id), w i) + (∑ i ∈ keep L m (Ray a b), w i),
    rise V G w L s m t r a b χ, rise V G w L s m t r b a χ]

def total (L : β → Flag E) (s m t : Finset β) (a : Form E) :=
  selected L s m a ∪ keep L t (front a)

def used (r a b : Form E) (X : Flag E) := ∃ i, ticket r a b i X

variable (V : Global cap) (r a b : Form E) (χ : Space E → Prop)

omit [Finite E] in
lemma prices_nonneg (G : Model β) (L : β → Flag E) (s m t : Finset β) (hw : ∀ i, 0 ≤ w i)
    (i : Fin 3) : 0 ≤ prices V G w L s m t r a b χ i := by
  fin_cases i
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hw i) (Finset.sum_nonneg fun i _ => hw i)
  all_goals exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

lemma Pack.signed (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    Target.signed.price V (prices V G w L s m t r a b χ) ≤
      cost V G w (keep L s (claimed a b χ) ∪ keep L m (inGate a b) ∪ keep L t (used r a b)) := by
  apply quotient V G w Target.signed _ (box L s m t r a b χ) _ hw
  · intro i j hj
    simp only [box,placed,Finset.mem_union,kept] at hj ⊢
    rcases hj with ((⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩)
    · exact .inl (.inl ⟨p,i,q⟩)
    · exact .inl (.inr ⟨p,i,q⟩)
    · exact .inr ⟨p,i,q⟩
  · exact fun _ _ _ _ _ _ => h.project
  · intro i
    fin_cases i
    · exact (h.base.centerPrice V a b χ hw).trans (cost_mono V G w Finset.subset_union_left)
    · refine (h.arm r a b χ V hw).trans (cost_mono _ _ _
        (Finset.union_subset_union (Finset.Subset.refl _) ?_))
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,.inl ⟨rfl,(kept.mp hi).2⟩⟩
    · refine (h.arm r b a χ V hw).trans (cost_mono _ _ _
        (Finset.union_subset_union ?_ ?_))
      · exact Finset.union_subset_union
          (fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1,by simp⟩) (Finset.Subset.refl _)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,.inr ⟨rfl,(kept.mp hi).2⟩⟩

lemma Pack.value (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (center a b χ Not), w i) +
      Target.signed.price V (prices V G w L s m t r a b χ) ≤
        cost V G w (total L s m t (a+b)) := by
  refine (add_le_add (centerValue V a b χ Not h.base.flags hw) (h.signed V r a b χ hw)).trans ?_
  refine (h.split V hw (subset _ _ _) (subset _ _ _) (subset _ _ _) (subset _ _ _) ?_ ?_ ?_ ?_).trans
    (cost_mono _ _ _ ?_)
  · intro i hi hj
    obtain ⟨_,r,g⟩ := kept.mp hi
    obtain ⟨_,_,l,p⟩ := kept.mp hj
    exact g (p (r.zero l))
  · intro i j k hi hj hk e
    obtain ⟨_,r,g⟩ := kept.mp hi
    obtain ⟨j',_,l,_⟩ := kept.mp hj
    apply g
    rcases hk with hk|hk
    · exact (coherent (χ := χ) (k := 0) e r (h.base.flags.dims j').1 l (kept.mp hk).2.1).1
    · obtain ⟨_,_,z,_⟩ := kept.mp hk
      exact (coherent e r (h.base.flags.dims j').1 l z).1
  · intro i j hi hj eq
    obtain ⟨_,_,g⟩ := kept.mp hj
    exact g.noCore eq.symm (kept.mp hi).2.1
  · intro i j k hi l
    obtain ⟨hi,v,q⟩ := kept.mp hi
    have dim := h.dim hi
    have d (j) (sj : j ∈ s) := h.base.flags.dims sj
    have co {j} (p : j ∈ keep L s (center a b χ Not)) : Core a b (L j) := (kept.mp p).2.1
    cases l with
    | xx sj sk _ _ lo up =>
      have inc : (L k).1 ≤ (L i).1 := (d k sk).1.trans up.le
      exact ⟨fun p _ => q.seen (d j sj) (lo.le.trans inc) dim (co p),
        fun p _ => q.seen (d k sk) inc dim (co p)⟩
    | tz tj sk _ _ eq =>
      exact ⟨fun p _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp p).1) tj,
        fun p _ => q.last eq (co p)⟩
    | tm tj sk =>
      exact ⟨fun p _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp p).1) tj,
        fun p _ => sk (kept.mp p).1⟩
    | xz sj sk _ _ side =>
      refine ⟨fun p _ => q.seen (d j sj) side.sub dim (co p),?_⟩
      intro p z
      rcases z with z|z|z
      · exact q.seen (d j sj) side.sub dim (co z)
      · obtain ⟨_,w,z,_⟩ := kept.mp z
        exact (kept.mp p).2.2 (side.force (d j sj) dim q (co p) z).2
      · exact Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ sj) (kept.mp z).1
  · intro i hi
    simp only [total,selected,Finset.mem_union,kept] at hi ⊢
    rcases hi with ⟨p,q⟩|((⟨p,_,e,_⟩|⟨p,_,e⟩)|⟨p,_,e⟩)
    · exact .inl (.inl ⟨p,q.1.2.2⟩)
    · exact .inl (.inl ⟨p,e.active (h.base.flags.dims p).1⟩)
    · exact .inl (.inr ⟨p,e.active⟩)
    · refine .inr ⟨p,?_⟩
      rcases e with ⟨_,e⟩|⟨_,e⟩
      · exact e.active
      · rw [add_comm]; exact e.active

end Shannon.Layer.Active.Return
