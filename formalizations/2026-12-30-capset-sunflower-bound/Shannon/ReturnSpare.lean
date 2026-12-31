module

public import Shannon.ReturnCount

@[expose] public section

/-!
# Separating missed marks in the joint test

On a reading through a mark the three lower spaces agree.
Thus a mark whose lower space is missed can be tried again
together with the flags whose upper spaces are missed.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial Chain Chain.Twin
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m : Finset β} {w : β → ℝ}
  {V : Global cap} {j k n : ℕ} {g l : ℝ}

def absent (a : Form E) (X : Flag E) := ¬hit a X.1

lemma retryMarks (h : Marked j G L s m) (a : Form E) :
    Marked j G L (keep L s (missed a)) (keep L m (absent a)) := by
  refine ⟨h.flags.sub (subset _ _ _),fun _ i u => h.dis (kept.mp i).1 (kept.mp u).1,
    fun _ i => h.dim (kept.mp i).1,?_⟩
  intro i u v hi hu hv e
  have old := Finset.union_subset_union (subset L s (missed a)) (subset L m (absent a))
  refine (h.pair (kept.mp hi).1 (old hu) (old hv) e).imp_right ?_
  rintro ⟨su,sv,q⟩
  exact ⟨(Finset.mem_union.mp hu).resolve_right fun x => h.dis su (kept.mp x).1,
    (Finset.mem_union.mp hv).resolve_right fun x => h.dis sv (kept.mp x).1,q⟩

lemma separateMarks (h : Marked j G L s m) (a : Form E) :
    let D := keep L s (missed a) ∪ keep L m (absent a)
    let U := keep L s (front a) ∪ keep L m (front a)
    Apart G D U (D ∪ U) := by
  intro D U i y z hi hy hz e
  have d : D ⊆ s ∪ m := Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have u : U ⊆ s ∪ m := Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have f := Finset.union_subset d u hz
  have n : ¬hit a (L i).1 := by
    rcases Finset.mem_union.mp hi with p|p
    · exact fun x => (kept.mp p).2 (x.mono (h.flags.dims (kept.mp p).1).1)
    exact (kept.mp p).2
  have b : hit a (L y).1 :=
    (Finset.mem_union.mp hy).elim (fun p => (kept.mp p).2) (fun p => (kept.mp p).2)
  have ne : (L i).1 ≠ (L y).1 := fun e => n (e.symm ▸ b)
  have same {i y z} (mi : i ∈ m) (uy : y ∈ s ∪ m) (uz : z ∈ s ∪ m) (e : Around G i y z) :
      (L i).1 = (L y).1 ∧ L y = L z := by
    rcases h.pair mi uy uz e with ⟨rfl,rfl⟩|⟨_,_,q⟩
    · exact ⟨rfl,rfl⟩
    exact q
  rcases Finset.mem_union.mp hi with p|p
  case inr => exact ne (same (kept.mp p).1 (u hy) f (.inl e)).1
  rcases Finset.mem_union.mp hy with q|q
  case inr =>
    have t := same (kept.mp q).1 f (d hi) (.inr (.inr e))
    exact ne (by rw [← t.2]; exact t.1.symm)
  by_cases mz : z ∈ m
  · exact ne (congrArg Prod.fst (same mz (d hi) (u hy) (.inr (.inl e))).2)
  have r : z ∈ keep L s (front a) ∨ z ∈ keep L s (missed a) := by
    rcases Finset.mem_union.mp hz with t|t
    · exact .inr ((Finset.mem_union.mp t).resolve_right fun w => mz (kept.mp w).1)
    · exact .inl ((Finset.mem_union.mp t).resolve_right fun w => mz (kept.mp w).1)
  rcases h.flags.separate e (.inr p) (.inl q) r with t|t
  · exact n (kept.mp t.1).2
  exact (kept.mp t.2.1).2 (b.mono (h.flags.dims (kept.mp q).1).1)

def simultaneous (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (A : Rows E) :=
  cost V G w (keep L s (flagTwo A) ∪ keep L m (markTwo A))

lemma combine (h : Marked (j+1) G L s m) (hg : Symm G) (hw : ∀ i, 0 ≤ w i)
    (a : Form E) (A : Rows E) :
    simultaneous V G w L (keep L s (missed a)) (keep L m (absent a)) A +
      simultaneous V G w (fun i => cut a (L i)) (keep L s (front a)) (keep L m (front a)) A ≤
    trial V G w L s m flagTwo markTwo (prepend a A) := by
  let T := keep L (keep L s (missed a)) (flagTwo A) ∪ keep L (keep L m (absent a)) (markTwo A)
  let U := keep (fun i => cut a (L i)) (keep L s (front a)) (flagTwo A) ∪
    keep (fun i => cut a (L i)) (keep L m (front a)) (markTwo A)
  have d : T ⊆ keep L s (missed a) ∪ keep L m (absent a) :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have u : U ⊆ keep L s (front a) ∪ keep L m (front a) :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have no := separateMarks h a
  refine sum_cost V hw (a := T) (b := U) (Finset.union_subset_union ?_ ?_)
    (Finset.union_subset_union ?_ ?_) hg ?_ ?_
  · intro i hi
    obtain ⟨t,x,y⟩ := kept.mp hi
    have le := le_inf (le_refl (L i).2) (miss (kept.mp t).2)
    exact kept.mpr ⟨(kept.mp t).1,x.mono le,y.mono le⟩
  · intro i hi
    obtain ⟨t,x,y⟩ := kept.mp hi
    have le := le_inf (le_refl (L i).1) (miss (kept.mp t).2)
    exact kept.mpr ⟨(kept.mp t).1,x.mono le,y.mono le⟩
  · exact fun _ t => kept.mpr ⟨(kept.mp (kept.mp t).1).1,(kept.mp t).2⟩
  · exact fun _ t => kept.mpr ⟨(kept.mp (kept.mp t).1).1,(kept.mp t).2⟩
  · exact fun _ _ _ ti tj tk e => no (d tj) (u tk) (Finset.mem_union_left _ (d ti)) (hg.rot e)
  · exact fun _ _ _ ti tj tk e => no (d tk) (u ti) (Finset.mem_union_right _ (u tj)) (hg.rot (hg.rot e))

end Shannon.Layer.Active.Return
