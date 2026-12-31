module

public import Shannon.ActiveBase

@[expose] public section

/-!
# Marks on a system of flags

A mark can meet two distinct vertices whose projected flags coincide.
Only their common lower space must be specified in advance. The system
retains the names of the vertices, even after a cut.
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

def Around (G : Model β) (i j k : β) : Prop :=
  G.H i j k ∨ G.H j k i ∨ G.H k i j

structure Marked (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System d G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  dim : ∀ ⦃i⦄, i ∈ m → Module.finrank F (L i).1 = d
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i=j ∧ j=k) ∨ (j ∈ s ∧ k ∈ s ∧ (L i).1 = (L j).1 ∧ L j = L k)

lemma Marked.cut (h : Marked (d+1) G L s m) (a : Form E) :
    Marked d G (fun i => Active.cut a (L i))
      (keep L s (fun X => hit a X.1)) (keep L m (fun X => hit a X.1)) := by
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2),
    fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,
    fun _ hi => rank_cut (kept.mp hi).2 (h.dim (kept.mp hi).1),?_⟩
  have mem {i} (hi : i ∈ keep L s (fun X => hit a X.1) ∪ keep L m (fun X => hit a X.1)) :
      i ∈ s ∪ m ∧ hit a (L i).1 := by
    simp only [Finset.mem_union,kept] at hi ⊢
    exact hi.elim (fun p => ⟨.inl p.1,p.2⟩) (fun p => ⟨.inr p.1,p.2⟩)
  intro i j k hi hj hk e
  obtain ⟨hj,aj⟩ := mem hj
  obtain ⟨hk,ak⟩ := mem hk
  exact (h.pair (kept.mp hi).1 hj hk e).imp_right fun ⟨j',k',eq,f⟩ =>
    ⟨kept.mpr ⟨j',aj⟩,kept.mpr ⟨k',ak⟩,congrArg (· ⊓ a.ker) eq,congrArg (Active.cut a) f⟩

lemma Marked.free (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i) (hr : r ⊆ m) :
    ∑ i ∈ r, w i ≤ cost V G w r := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block G r) (fun i => w i.val) (fun _ => hw _)
  intro i j k e
  rcases h.pair (hr i.property) (Finset.mem_union_right _ (hr j.property))
      (Finset.mem_union_right _ (hr k.property)) (.inl e) with ⟨a,b⟩|p
  · exact ⟨Subtype.ext a,Subtype.ext b⟩
  · exact (h.dis p.1 (hr j.property)).elim

/-- A crossing can involve a mark only if a flag on the other side has
the prescribed lower space. -/
lemma Marked.split (h : Marked d G L s m) (hw : ∀ i, 0 ≤ w i)
    (ht : t ⊆ s) (hu : u ⊆ s) (hr : r ⊆ m)
    (dis : ∀ ⦃i⦄, i ∈ t → i ∈ u → False)
    (no : ∀ ⦃i j k⦄, i ∈ t → j ∈ u → k ∈ t ∨ k ∈ u → Edge (L i) (L j) (L k) → False)
    (sep : ∀ ⦃i j⦄, i ∈ t → j ∈ r → (L i).1 ≠ (L j).1) :
    cost V G w t + cost V G w (u ∪ r) ≤ cost V G w (t ∪ (u ∪ r)) := by
  let f : Fin 2 → Finset β := ![t,u ∪ r]
  have sub' (a : Fin 2) : f a ⊆ t ∪ (u ∪ r) := by
    fin_cases a
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have mem {a : Fin 2} {i} (hi : i ∈ f a) : i ∈ s ∪ m := by
    rcases Finset.mem_union.mp (sub' a hi) with h'|h'
    · exact Finset.mem_union_left _ (ht h')
    · exact Finset.union_subset_union hu hr h'
  have sides {a : Fin 2} {i} (hi : i ∈ f a) (si : i ∈ s) :
      (a=0 → i ∈ t) ∧ (a=1 → i ∈ u) := by
    constructor
    · rintro rfl; exact hi
    · rintro rfl
      exact (Finset.mem_union.mp (show i ∈ u ∪ r from hi)).resolve_right fun p => h.dis si (hr p)
  have unique {a b : Fin 2} {i} (hi : i ∈ f a) (hj : i ∈ f b) : a=b := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (dis hi ((sides hj (ht hi)).2 rfl)).elim
    · exact (dis hj ((sides hi (ht hj)).2 rfl)).elim
    · rfl
  have mark {i j k} {a b c : Fin 2} (hi : i ∈ f a) (hj : j ∈ f b) (hk : k ∈ f c)
      (mi : i ∈ m) (e : Around G i j k) : a=b ∧ b=c := by
    rcases h.pair mi (mem hj) (mem hk) e with ⟨rfl,rfl⟩|⟨_,_,p,q⟩
    · exact ⟨unique hi hj,unique hj hk⟩
    have ha : a=1 := by
      fin_cases a
      · exact (h.dis (ht hi) mi).elim
      · rfl
    subst a
    have ri := (Finset.mem_union.mp (show i ∈ u ∪ r from hi)).resolve_left fun x => h.dis (hu x) mi
    have same {z l} (hz : z ∈ f l) (hz' : (L i).1 = (L z).1) : l=1 := by
      fin_cases l
      · exact (sep hz ri hz'.symm).elim
      · rfl
    exact ⟨(same hj p).symm,(same hj p).trans (same hk (q ▸ p)).symm⟩
  have mono {a b c : Fin 2} {i j k} (hi : i ∈ f a) (hj : j ∈ f b) (hk : k ∈ f c)
      (si : i ∈ s) (sj : j ∈ s) (sk : k ∈ s) (e : Edge (L i) (L j) (L k)) : a=b ∧ b=c := by
    have check : ∀ a b c : Fin 2, (a=0 → b=1 → False) → (b=0 → c=1 → False) →
        (c=0 → a=1 → False) → a=b ∧ b=c := by decide
    have side {a i} (hi : i ∈ f a) (si : i ∈ s) : i ∈ t ∨ i ∈ u := by
      fin_cases a
      · exact .inl hi
      · exact .inr ((sides hi si).2 rfl)
    apply check
    · exact fun x y => no ((sides hi si).1 x) ((sides hj sj).2 y) (side hk sk) e
    · exact fun x y => no ((sides hj sj).1 x) ((sides hk sk).2 y) (side hi si) e.rotate
    · exact fun x y => no ((sides hk sk).1 x) ((sides hi si).2 y) (side hj sj) e.rotate.rotate
  have proj (a b c : Fin 2) (i j k : β) (hi : i ∈ f a) (hj : j ∈ f b)
      (hk : k ∈ f c) (e : G.H i j k) : (independent (Fin 2)).H a b c := by
    rcases Finset.mem_union.mp (mem hi) with si|mi
    case inr => exact mark hi hj hk mi (.inl e)
    rcases Finset.mem_union.mp (mem hj) with sj|mj
    case inr =>
      obtain ⟨bc,ca⟩ := mark hj hk hi mj (.inr (.inr e))
      exact ⟨(bc.trans ca).symm,bc⟩
    rcases Finset.mem_union.mp (mem hk) with sk|mk
    case inr =>
      obtain ⟨ca,ab⟩ := mark hk hi hj mk (.inr (.inl e))
      exact ⟨ab,(ca.trans ab).symm⟩
    rcases h.flags.edges si sj sk e with ⟨rfl,rfl⟩|g|g
    · exact ⟨unique hi hj,unique hj hk⟩
    · exact mono hi hj hk si sj sk g
    · obtain ⟨ac,cb⟩ := mono hi hk hj si sk sj g
      exact ⟨ac.trans cb,cb.symm⟩
  have q := quotient V G w (independent (Fin 2)) _ f (fun i => cost V G w (f i))
    hw sub' proj (fun _ => le_rfl)
  rw [independent_price V _ (fun _ => cost_nonneg _ _ _ _),Fin.sum_univ_two] at q
  exact q

end Shannon.Layer.Active
