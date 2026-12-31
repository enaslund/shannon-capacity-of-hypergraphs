module

public import Shannon.MarkedGates

@[expose] public section

/-!
# Value of the signed pieces with marks
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u r : Finset β} {w : β → ℝ}
  {V : Global T} {d : ℕ}

variable (V : Global T) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (a b : Form E) (χ : Space E → Prop)

def selected := keep L s (active a) ∪ keep L m (fun X => hit a X.1)
def highPiece := keep L s (High a b) ∪ keep L m (Full a b)

def markedArm :=
  cost V G w (highPiece L s m a b) + cost V G w (keep L s (Low a b χ))

def markedPrices : Fin 3 → ℝ :=
  ![(∑ i ∈ keep L s (center a b χ id), w i) + (∑ i ∈ keep L m (Ray a b), w i),
    markedArm V G w L s m a b χ, markedArm V G w L s m b a χ]

omit [Finite E] in
lemma markedPrices_nonneg (hw : ∀ i, 0 ≤ w i) (i : Fin 3) :
    0 ≤ markedPrices V G w L s m a b χ i := by
  fin_cases i
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hw i) (Finset.sum_nonneg fun i _ => hw i)
  all_goals exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

def inGate (X : Flag E) : Prop := ∃ i, gate a b i X

variable {G w L s m}

lemma Marked.arm (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) :
    markedArm V G w L s m a b χ ≤
      cost V G w (keep L s (Arm a b χ) ∪ keep L m (Full a b)) := by
  rw [markedArm,add_comm]
  refine (h.split hw (subset _ _ _) (subset _ _ _) (subset _ _ _) ?_ ?_ ?_).trans
    (cost_mono _ _ _ ?_)
  · intro i hi hi'
    exact (kept.mp hi).2.1 ((kept.mp hi').2.1.mono (h.flags.dims (kept.mp hi).1).1)
  · intro i j k hi hj _ e
    exact (kept.mp hi).2.1 ((kept.mp hj).2.1.mono e.next)
  · intro i j hi hj eq
    have ha : hit a (L i).1 := eq.symm ▸ (kept.mp hj).2.1
    exact (kept.mp hi).2.1 (ha.mono (h.flags.dims (kept.mp hi).1).1)
  · intro i hi
    simp only [Finset.mem_union,kept] at hi ⊢
    rcases hi with ⟨p,q⟩|⟨p,q⟩|p
    · exact .inl ⟨p,.inr q⟩
    · exact .inl ⟨p,.inl q⟩
    · exact .inr p

lemma Marked.centerPrice (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (Active.center a b χ id), w i) + (∑ i ∈ keep L m (Ray a b), w i) ≤
      cost V G w (placed L s m a b χ 0) := by
  refine (add_le_add (centerValue V a b χ id h.flags hw) (h.free (V := V) hw (subset _ _ _))).trans ?_
  have p := h.split (V := V) hw (subset L s (Active.center a b χ id)) (Finset.empty_subset s)
    (subset L m (Ray a b)) (fun _ _ hi => by simp at hi) (fun _ _ _ _ hj => by simp at hj)
    (fun _ _ hi hj e => gate.noCore (i := 0) (a := a) (b := b) (kept.mp hj).2
      e.symm (kept.mp hi).2.1)
  rw [Finset.empty_union] at p
  refine p.trans (cost_mono _ _ _ (Finset.union_subset_union ?_ (Finset.Subset.refl _)))
  intro i hi
  obtain ⟨hi,r,t⟩ := kept.mp hi
  exact kept.mpr ⟨hi,r,fun _ => t⟩

lemma Marked.signed (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) :
    Target.signed.price V (markedPrices V G w L s m a b χ) ≤
      cost V G w (keep L s (claimed a b χ) ∪ keep L m (inGate a b)) := by
  apply quotient V G w Target.signed _ (placed L s m a b χ) _ hw
  · intro i j hj
    rcases Finset.mem_union.mp hj with p|p
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp p).1,i,(kept.mp p).2⟩)
    · exact Finset.mem_union_right _ (kept.mpr ⟨(kept.mp p).1,i,(kept.mp p).2⟩)
  · exact fun _ _ _ _ _ _ => h.project
  · intro i
    fin_cases i
    · exact h.centerPrice V a b χ hw
    · refine (h.arm V a b χ hw).trans (cost_mono _ _ _
        (Finset.union_subset_union ?_ (Finset.Subset.refl _)))
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,by simp⟩
    · refine (h.arm V b a χ hw).trans (cost_mono _ _ _
        (Finset.union_subset_union ?_ (Finset.Subset.refl _)))
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,by simp⟩

theorem Marked.value (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (center a b χ Not), w i) +
      Target.signed.price V (markedPrices V G w L s m a b χ) ≤
        cost V G w (selected L s m (a+b)) := by
  refine (add_le_add (centerValue V a b χ Not h.flags hw) (h.signed V a b χ hw)).trans ?_
  refine (h.split hw (subset _ _ _) (subset _ _ _) (subset _ _ _) ?_ ?_ ?_).trans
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
    · exact (coherent (χ := χ) (k := 0) e r (h.flags.dims j').1 l (kept.mp hk).2.1).1
    · obtain ⟨_,_,z,_⟩ := kept.mp hk
      exact (coherent e r (h.flags.dims j').1 l z).1
  · intro i j hi hj eq
    obtain ⟨_,_,g⟩ := kept.mp hj
    exact g.noCore eq.symm (kept.mp hi).2.1
  · intro i hi
    rcases Finset.mem_union.mp hi with p|p
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp p).1,(kept.mp p).2.1.2.2⟩)
    rcases Finset.mem_union.mp p with q|q
    · obtain ⟨hi,_,r,_⟩ := kept.mp q
      exact Finset.mem_union_left _ (kept.mpr ⟨hi,r.active (h.flags.dims hi).1⟩)
    · obtain ⟨hi,_,r⟩ := kept.mp q
      exact Finset.mem_union_right _ (kept.mpr ⟨hi,r.active⟩)

end Shannon.Layer.Active
