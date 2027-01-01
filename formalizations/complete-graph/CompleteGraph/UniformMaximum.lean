module

public import CompleteGraph.Threshold

@[expose] public section

/-!
# The finite extremal function M₃(r)

A three-sunflower-free family of nonempty r-sets has a transversal
of size at most 2r. Deleting a common point on a fiber reduces the
uniformity. This gives a finite maximum for each r, even when the
ground set size is arbitrary.
-/

noncomputable section
namespace Shannon.Complete
open Set

variable {d r : ℕ} {ι : Type} {A : ι → Set (Fin d)}

namespace Uniform

lemma hit (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r) (hr : 0 < r) :
    ∃ X : Set (Fin d), X.ncard ≤ 2*r ∧ ∀ i, (X ∩ A i).Nonempty := by
  have pos (i) : A i ≠ ∅ := by
    intro h
    apply hr.ne
    simpa [h] using hu i
  have diff {i j} (h : A i ∩ A j = ∅) : i ≠ j := by
    rintro rfl
    exact pos i (by simpa using h)
  by_cases empty : IsEmpty ι
  · exact ⟨∅,by simp,fun i => isEmptyElim i⟩
  obtain ⟨i⟩ := not_isEmpty_iff.mp empty
  by_cases ex : ∃ j, A i ∩ A j = ∅
  · obtain ⟨j,ij⟩ := ex
    refine ⟨A i ∪ A j,(ncard_union_le _ _).trans (by rw [hu,hu,two_mul]),?_⟩
    intro k
    by_contra bad
    have jk : A j ∩ A k = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x h => bad ⟨x,Or.inr h.1,h.2⟩
    have ki : A k ∩ A i = ∅ := eq_empty_iff_forall_notMem.mpr
      fun x h => bad ⟨x,Or.inl h.2,h.1⟩
    exact hA.2 i j k (diff ij) (diff jk) (diff ki)
      ⟨ij.trans jk.symm,jk.trans ki.symm⟩
  refine ⟨A i,by rw [hu]; omega,fun j => ?_⟩
  exact nonempty_iff_ne_empty.mpr fun e => ex ⟨j,e⟩

def erase (A : ι → Set (Fin d)) (x : Fin d) (i : {i // x ∈ A i}) : Set (Fin d) :=
  A i \ {x}

lemma erased (hA : SunflowerFree A) (x : Fin d) : SunflowerFree (erase A x) := by
  have recover (i : {i // x ∈ A i}) : insert x (erase A x i) = A i :=
    by
      ext y
      by_cases e : y = x
      · simp [e,i.property]
      · simp [erase,e]
  have meet (i j : {i // x ∈ A i}) :
      insert x (erase A x i ∩ erase A x j) = A i ∩ A j := by
    rw [← recover i,← recover j]
    ext
    simp
    tauto
  constructor
  · intro i j e
    exact Subtype.ext (hA.1 ((recover i).symm.trans
      ((congrArg (insert x) e).trans (recover j))))
  rintro i j k ij jk ki ⟨a,b⟩
  apply hA.2 i j k (ij ∘ Subtype.ext) (jk ∘ Subtype.ext) (ki ∘ Subtype.ext)
  exact ⟨(meet i j).symm.trans ((congrArg (insert x) a).trans (meet j k)),
    (meet j k).symm.trans ((congrArg (insert x) b).trans (meet k i))⟩

theorem factorial_bound [Fintype ι] (hA : SunflowerFree A)
    (hu : ∀ i, (A i).ncard = r) : Fintype.card ι ≤ 2^r * r.factorial := by
  classical
  induction r generalizing ι with
  | zero =>
    simp only [pow_zero,Nat.factorial_zero,one_mul,Fintype.card_le_one_iff]
    exact fun i j => hA.1 (((ncard_eq_zero (Set.toFinite _)).mp (hu i)).trans
      ((ncard_eq_zero (Set.toFinite _)).mp (hu j)).symm)
  | succ r ih =>
    obtain ⟨X,hX,cover⟩ := hit hA hu (Nat.succ_pos r)
    choose f h using cover
    let Y (x : X) := {i // x.val ∈ A i}
    let g (i : ι) : Σ x : X, Y x := ⟨⟨f i,(h i).1⟩,i,(h i).2⟩
    have inj : Function.Injective g := fun _ _ e =>
      congrArg (fun u : Σ x : X, Y x => u.2.val) e
    have bound (x : X) : Fintype.card (Y x) ≤ 2^r * r.factorial := by
      apply ih (erased hA x.val)
      intro i
      rw [erase,ncard_sdiff_singleton_of_mem i.property,hu,Nat.add_sub_cancel]
    refine (Fintype.card_le_of_injective g inj).trans ?_
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _x : X, 2^r * r.factorial := Finset.sum_le_sum fun x _ => bound x
      _ = X.ncard * (2^r * r.factorial) := by
        rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card]
      _ ≤ 2*(r+1) * (2^r * r.factorial) := Nat.mul_le_mul_right _ hX
      _ = _ := by rw [pow_succ,Nat.factorial_succ]; ring

def sizes (r : ℕ) : Set ℕ :=
  {m | ∃ (d : ℕ) (ι : Type) (f : Fintype ι) (A : ι → Set (Fin d)),
    SunflowerFree A ∧ (∀ i, (A i).ncard = r) ∧ @Fintype.card ι f = m}

lemma unit (r : ℕ) : 1 ∈ sizes r := by
  refine ⟨r,Unit,inferInstance,fun _ => Set.univ,?_,by simp,by simp⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ h => (h (Subsingleton.elim _ _)).elim⟩

lemma bounded (r : ℕ) : BddAbove (sizes r) := by
  refine ⟨2^r * r.factorial,?_⟩
  rintro _ ⟨d,ι,f,A,hA,hu,rfl⟩
  exact factorial_bound hA hu

end Uniform

/-- Maximum size of a three-sunflower-free r-uniform family. -/
def M₃ (r : ℕ) : ℕ := sSup (Uniform.sizes r)

theorem M₃_attained (r : ℕ) : M₃ r ∈ Uniform.sizes r :=
  Nat.sSup_mem ⟨1,Uniform.unit r⟩ (Uniform.bounded r)

theorem le_M₃ [Fintype ι] (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r) :
    Fintype.card ι ≤ M₃ r :=
  le_csSup (Uniform.bounded r) ⟨d,ι,inferInstance,A,hA,hu,rfl⟩

end Shannon.Complete
