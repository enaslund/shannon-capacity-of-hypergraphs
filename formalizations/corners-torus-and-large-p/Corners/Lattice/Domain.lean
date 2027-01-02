module

public import Corners.Lattice.Select

/-! # From isolated representatives to a bounded measurable section -/

@[expose] public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory Set Ball
open scoped ENNReal

variable {n d : ℕ} {R D : ℝ}

/-- Fill in every missing coset with its standard representative. -/
lemma extend {E : Set (Vec d)} (hm : MeasurableSet E) (hi : InjOn (project d) E)
    {M : ℝ} (hb : ∀ u ∈ E, ‖u‖ ≤ M) :
    ∃ a, Lift 1 (d := d) a ∧ ∀ u ∈ E, a (project d u) = u := by
  classical
  let P := project d
  let a : Torus d → Vec d := fun x =>
    if h : x ∈ P '' E then h.choose else section0 d x
  have left (u) (hu : u ∈ E) : a (P u) = u := by
    have h : P u ∈ P '' E := ⟨u,hu,rfl⟩
    rw [show a (P u) = h.choose by unfold a; rw [dite_eq_left h]]
    exact hi h.choose_spec.1 hu h.choose_spec.2
  have base (x) (hx : x ∉ P '' E) : a x = section0 d x := by unfold a; rw [dite_eq_right hx]
  refine ⟨a,⟨?_,⟨max M 1,?_⟩,?_⟩,left⟩
  · intro B hB
    have h : a ⁻¹' B = P '' (E ∩ B) ∪ ((P '' E)ᶜ ∩ section0 d ⁻¹' B) := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ P '' E
        · obtain ⟨u,hu,rfl⟩ := h
          exact Or.inl ⟨u,⟨hu,by rwa [mem_preimage,left u hu] at hx⟩,rfl⟩
        · exact Or.inr ⟨h,by rwa [mem_preimage,base x h] at hx⟩
      · rintro (⟨u,⟨hu,hb⟩,rfl⟩|⟨hx,hb⟩)
        · rwa [mem_preimage,left _ hu]
        · rwa [mem_preimage,base _ hx]
    rw [h]
    have t {A : Set (Vec d)} (hA : MeasurableSet A) : MeasurableSet (P '' A) := by
      simpa [P] using chart_image 0 hA
    exact (t (hm.inter hB)).union ((t hm).compl.inter (hB.preimage (section_preserves d).measurable))
  · intro x i
    by_cases hx : x ∈ P '' E
    · obtain ⟨u,hu,rfl⟩ := hx
      rw [left _ hu,← Real.norm_eq_abs]
      exact (norm_le_pi_norm u i).trans ((hb u hu).trans (le_max_left _ _))
    · rw [base x hx,section0,abs_of_nonneg (rep_range _).1]
      exact (rep_range _).2.le.trans (le_max_right _ _)
  · intro x i
    rw [one_smul]
    by_cases hx : x ∈ P '' E
    · obtain ⟨u,hu,rfl⟩ := hx
      rw [left _ hu]; rfl
    · rw [base x hx]; exact coe_rep _

lemma domain {E : Set (Vec d)} (hm : MeasurableSet E) (hi : InjOn (project d) E)
    {M : ℝ} (hb : ∀ u ∈ E, ‖u‖ ≤ M) :
    ∃ (S : Block d) (a : Torus d → Vec d), MeasurableSet S ∧ Lift 1 a ∧
      volume.real (sumsIn E E E) ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → (a x,a y) ∈ sumsIn E E E ∧ a x + a y = a (x+y) := by
  obtain ⟨a,ha,he⟩ := extend hm hi hb
  let S := Prod.map a a ⁻¹' sumsIn E E E
  have hS : MeasurableSet S := (sumsIn_measurable hm hm hm).preimage (ha.1.prodMap ha.1)
  have eq (x) : project d (a x) = x :=
    funext fun i => (ha.2.2 x i).trans (one_smul _ _)
  refine ⟨S,a,hS,ha,?_,fun x y h => ⟨h,?_⟩⟩
  · have h := chart_prod (i := 0) (j := 0) hm hm hi hi hS
    simp only [add_zero] at h
    rw [measureReal_def, measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply le_trans _ (measure_mono (inter_subset_left (s := S) (t := ((project d '' E) ×ˢ (project d '' E)))))
    rw [h]
    apply measure_mono
    rintro ⟨u,v⟩ h
    refine ⟨?_,h.1,h.2.1⟩
    change (a (project d u),a (project d v)) ∈ sumsIn E E E
    rw [he _ h.1,he _ h.2.1]
    exact h
  · have k := he (a x+a y) h.2.2
    rw [map_add,eq,eq] at k
    exact k.symm

lemma shear_continuous (hD : 0 < D) (θ : Vec n) : Continuous (shear hD θ) := by
  have hc : Continuous (coords n) := by
    change Continuous (fun x : Vec (n+1) => (x 0,fun i : Fin n => x i.succ))
    fun_prop
  have hu : Continuous (coords n).symm := by
    apply continuous_pi
    intro i
    induction i using Fin.cases with
    | zero =>
      have e (p : ℝ × Vec n) : (coords n).symm p 0 = p.1 :=
        congrArg Prod.fst ((coords n).apply_symm_apply p)
      simp_rw [e]
      exact continuous_fst
    | succ i =>
      have e (p : ℝ × Vec n) : (coords n).symm p i.succ = p.2 i :=
        congrArg (fun z => z.2 i) ((coords n).apply_symm_apply p)
      simp_rw [e]
      fun_prop
  exact hu.comp (show Continuous (fun z : ℝ × Vec n => (z.1/D,z.2-(z.1/D) • θ))
    by fun_prop |>.comp hc)

end Corners.Lattice
