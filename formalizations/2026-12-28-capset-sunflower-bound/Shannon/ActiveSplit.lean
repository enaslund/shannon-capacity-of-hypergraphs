module

public import Shannon.ActiveGates

@[expose] public section

/-!
# Valuation of the prescribed pieces

Work inside the original vertex set throughout. For the two signed arms
we can add the two contributions because an edge cannot go from a low
flag to a high flag in its cyclic order. A center failing the selector
can be charged separately, since no proper edge can touch it.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

structure System (d : ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) : Prop where
  dims : ∀ ⦃i⦄, i ∈ s → Dims d (L i)
  edges : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
    (i=j ∧ j=k) ∨ Edge (L i) (L j) (L k) ∨ Edge (L i) (L k) (L j)

variable {V : Global T} {G : Model β} {L : β → Flag E} {s t u : Finset β}
    {d : ℕ} {w : β → ℝ}

lemma System.sub (h : System d G L s) (ht : t ⊆ s) : System d G L t :=
  ⟨fun _ hi => h.dims (ht hi),fun _ _ _ hi hj hk => h.edges (ht hi) (ht hj) (ht hk)⟩

lemma System.after_cut (h : System (d+1) G L s) (a : Form E) (ht : t ⊆ s)
    (ha : ∀ ⦃i⦄, i ∈ t → hit a (L i).1) :
    System d G (fun i => cut a (L i)) t := by
  refine ⟨fun _ hi => (h.dims (ht hi)).after_cut (ha hi),?_⟩
  intro i j k hi hj hk e
  exact (h.edges (ht hi) (ht hj) (ht hk) e).imp_right fun f =>
    f.imp (fun g => g.after_cut (ha hi) (ha hj) (ha hk))
      (fun g => g.after_cut (ha hi) (ha hk) (ha hj))

lemma System.free (V : Global T) (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (no : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → Edge (L i) (L j) (L k) → False) :
    ∑ i ∈ s, w i ≤ cost V G w s := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block G s) (fun i => w i.val) (fun _ => hw _)
  intro i j k e
  rcases h.edges i.property j.property k.property e with ⟨a,b⟩|g|g
  · exact ⟨Subtype.ext a,Subtype.ext b⟩
  · exact (no i.property j.property k.property g).elim
  · exact (no i.property k.property j.property g).elim

lemma System.split (V : Global T) (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (ht : t ⊆ s) (hu : u ⊆ s)
    (dis : ∀ ⦃i⦄, i ∈ t → i ∈ u → False)
    (no : ∀ ⦃i j k⦄, i ∈ t → j ∈ u → k ∈ t ∨ k ∈ u → Edge (L i) (L j) (L k) → False) :
    cost V G w t + cost V G w u ≤ cost V G w s := by
  let f : Fin 2 → Finset β := ![t,u]
  let v (i : Fin 2) := cost V G w (f i)
  have sub' (i : Fin 2) : f i ⊆ s := by fin_cases i; exact ht; exact hu
  have mem {a : Fin 2} {i} (hi : i ∈ f a) : i ∈ t ∨ i ∈ u := by
    fin_cases a
    · exact .inl hi
    · exact .inr hi
  have unique {a b : Fin 2} {i} (hi : i ∈ f a) (hi' : i ∈ f b) : a=b := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (dis hi hi').elim
    · exact (dis hi' hi).elim
    · rfl
  have mono {a b c : Fin 2} {i j k} (hi : i ∈ f a) (hj : j ∈ f b) (hk : k ∈ f c)
      (e : Edge (L i) (L j) (L k)) : a=b ∧ b=c := by
    have check : ∀ a b c : Fin 2, (a=0 → b=1 → False) → (b=0 → c=1 → False) →
        (c=0 → a=1 → False) → a=b ∧ b=c := by decide
    apply check
    · rintro rfl rfl; exact no hi hj (mem hk) e
    · rintro rfl rfl; exact no hj hk (mem hi) e.rotate
    · rintro rfl rfl; exact no hk hi (mem hj) e.rotate.rotate
  have proj (a b c : Fin 2) (i j k : β) (hi : i ∈ f a) (hj : j ∈ f b)
      (hk : k ∈ f c) (e : G.H i j k) : (independent (Fin 2)).H a b c := by
    rcases h.edges (sub' _ hi) (sub' _ hj) (sub' _ hk) e with ⟨rfl,rfl⟩|g|g
    · exact ⟨unique hi hj,unique hj hk⟩
    · exact mono hi hj hk g
    · obtain ⟨ac,cb⟩ := mono hi hk hj g
      exact ⟨ac.trans cb,cb.symm⟩
  have q := quotient V G w (independent (Fin 2)) s f v hw sub' proj (fun _ => le_rfl)
  rw [independent_price V _ (fun _ => cost_nonneg _ _ _ _),Fin.sum_univ_two] at q
  exact q

def keep (L : β → Flag E) (s : Finset β) (P : Flag E → Prop) : Finset β :=
  s.filter fun i => P (L i)

omit [FiniteDimensional F E] in
@[simp] lemma kept {P : Flag E → Prop} {i : β} : i ∈ keep L s P ↔ i ∈ s ∧ P (L i) :=
  Finset.mem_filter

omit [FiniteDimensional F E] in
lemma subset (L : β → Flag E) (s : Finset β) (P : Flag E → Prop) :
    keep L s P ⊆ s := Finset.filter_subset _ _

variable (V : Global T) (G : Model β) (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (a b : Form E) (χ : Space E → Prop)

def armPrice :=
  cost V G w (keep L s (High a b)) + cost V G w (keep L s (Low a b χ))

def center (selected : Prop → Prop) (X : Flag E) : Prop :=
  Core a b X ∧ selected (χ X.1)

def part (i : Fin 3) (X : Flag E) : Prop := Read a b χ i X ∧ (i=0 → χ X.1)

def weights : Fin 3 → ℝ :=
  ![∑ i ∈ keep L s (center a b χ id), w i,
    armPrice V G w L s a b χ, armPrice V G w L s b a χ]

omit [FiniteDimensional F E] in
lemma weights_nonneg (hw : ∀ i, 0 ≤ w i) (i : Fin 3) :
    0 ≤ weights V G w L s a b χ i := by
  fin_cases i
  · exact Finset.sum_nonneg fun i _ => hw i
  all_goals exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

variable {G w L s}

lemma armValue (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    armPrice V G w L s a b χ ≤ cost V G w (keep L s (Arm a b χ)) := by
  rw [armPrice,add_comm]
  apply (h.sub (subset _ _ _)).split V hw
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1,.inr (kept.mp hi).2⟩
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1,.inl (kept.mp hi).2⟩
  · intro i hi hi'
    exact (kept.mp hi).2.1 ((kept.mp hi').2.1.mono (h.dims (kept.mp hi).1).1)
  · intro i j k hi hj _ e
    exact (kept.mp hi).2.1 ((kept.mp hj).2.1.mono e.next)

lemma centerValue (p : Prop → Prop) (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ keep L s (center a b χ p), w i ≤ cost V G w (keep L s (center a b χ p)) := by
  apply (h.sub (subset _ _ _)).free V hw
  intro i j k hi hj hk e
  exact incompatible e (kept.mp hi).2.1 (kept.mp hj).2.1.2.2 (kept.mp hk).2.1


def claimed (X : Flag E) : Prop := ∃ i, part a b χ i X

lemma signedValue (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    signed.price V (weights V G w L s a b χ) ≤ cost V G w (keep L s (claimed a b χ)) := by
  apply quotient V G w signed _ (fun i => keep L s (part a b χ i)) _ hw
  · exact fun i j hj => kept.mpr ⟨(kept.mp hj).1, i, (kept.mp hj).2⟩
  · intro r t u i j k hi hj hk e
    obtain ⟨i',a',_⟩ := kept.mp hi
    obtain ⟨j',b',_⟩ := kept.mp hj
    obtain ⟨k',c',_⟩ := kept.mp hk
    rcases h.edges i' j' k' e with ⟨rfl,rfl⟩|g|g
    · exact diagonal a' b' c'
    · exact project g (h.dims i').1 (h.dims j').1 (h.dims k').1 a' b' c'
    · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
      exact swap _ _ _ (project g (h.dims i').1 (h.dims k').1 (h.dims j').1 a' c' b')
  · intro i
    fin_cases i
    · refine (centerValue V a b χ id h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1,fun _ => (kept.mp hi).2.2⟩
    · refine (armValue V a b χ h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,by simp⟩
    · refine (armValue V b a χ h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,by simp⟩

def active (a : Form E) (X : Flag E) := hit a X.2

/-- The estimate before any of the three rows has been averaged. -/
theorem value (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (center a b χ Not), w i) + signed.price V (weights V G w L s a b χ) ≤
      cost V G w (keep L s (active (a+b))) := by
  refine (add_le_add (centerValue V a b χ Not h hw) (signedValue V a b χ h hw)).trans ?_
  apply (h.sub (subset _ _ _)).split V hw
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1.2.2⟩
  · intro i hi
    obtain ⟨hi',_,r,_⟩ := kept.mp hi
    exact kept.mpr ⟨hi',r.active (h.dims hi').1⟩
  · intro i hi hj
    obtain ⟨_,r,g⟩ := kept.mp hi
    obtain ⟨_,_,l,p⟩ := kept.mp hj
    exact g (p (r.zero l))
  · intro i j k hi hj hk e
    obtain ⟨_,r,g⟩ := kept.mp hi
    obtain ⟨j',_,l,_⟩ := kept.mp hj
    apply g
    rcases hk with hk|hk
    · exact (coherent (χ := χ) (k := 0) e r (h.dims j').1 l (kept.mp hk).2.1).1
    · obtain ⟨_,_,m,_⟩ := kept.mp hk
      exact (coherent e r (h.dims j').1 l m).1

end Shannon.Layer.Active

