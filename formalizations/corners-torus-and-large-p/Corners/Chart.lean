module

public import Corners.Trim
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Measure on an injective sheet of the quotient map -/

@[expose] public section
noncomputable section
namespace Corners
open Set MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {u v : Vec d}

@[fun_prop] lemma project_continuous (d : ℕ) : Continuous (project d) := by
  change Continuous (fun u : Vec d => fun i => (u i : UnitAddCircle))
  fun_prop

@[fun_prop] lemma project_measurable (d : ℕ) : Measurable (project d) :=
  (project_continuous d).measurable

def cube (d : ℕ) : Set (Vec d) := Set.univ.pi fun _ => Ico 0 1

lemma cube_measurable (d : ℕ) : MeasurableSet (cube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

def section0 (d : ℕ) (x : Torus d) : Vec d := fun i => rep (x i)

@[simp] lemma project_section (x : Torus d) : project d (section0 d x) = x :=
  funext fun _ => coe_rep _

lemma section_project (hu : u ∈ cube d) : section0 d (project d u) = u :=
  funext fun i => rep_coe (hu i (mem_univ _))

lemma cube_preserves (d : ℕ) : MeasurePreserving (project d) (volume.restrict (cube d)) volume := by
  rw [cube,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi (β := fun _ : Fin d => UnitAddCircle) (fun _ => volume.restrict (Ico (0:ℝ) 1)) (fun _ => volume)
    (fun _ => mk_preserves)

lemma section_preserves (d : ℕ) : MeasurePreserving (section0 d) volume (volume.restrict (cube d)) := by
  change MeasurePreserving (fun x : Torus d => fun i => rep (x i)) _ _
  rw [cube,volume_pi,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume.restrict (Ico (0:ℝ) 1))
    (fun _ => rep_preserves)

abbrev Periods (d : ℕ) := (project d).ker

instance countable_periods (d : ℕ) : Countable (Periods d) := by
  change Countable ↥((Periods d : Set (Vec d)))
  rw [Set.countable_coe_iff]
  refine (Set.countable_range (fun z : Fin d → ℤ => fun i => (z i : ℝ))).mono ?_
  intro u hu
  have h : project d u = 0 := hu
  have hi (i : Fin d) : ∃ n : ℤ, (n : ℝ) = u i := by
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x := u i)).mp (congrFun h i)
    exact ⟨n,by simpa [zsmul_eq_mul] using hn⟩
  choose z hz using hi
  exact ⟨z,funext hz⟩

lemma cube_fundamental (d : ℕ) : IsAddFundamentalDomain (Periods d) (cube d) volume := by
  apply IsAddFundamentalDomain.mk' (cube_measurable d).nullMeasurableSet
  intro u
  have h : section0 d (project d u) - u ∈ Periods d := by
    rw [Periods, AddMonoidHom.mem_ker, map_sub, project_section, sub_self]
  refine ⟨⟨_,h⟩,?_,?_⟩
  · change section0 d (project d u) - u + u ∈ cube d
    rw [sub_add_cancel]
    exact fun _ _ => rep_range _
  · intro g hg
    have e := section_project (u := (g : Vec d)+u) hg
    rw [map_add,show project d g = 0 from g.property, zero_add] at e
    apply Subtype.ext
    exact (eq_sub_iff_add_eq).mpr e.symm

lemma chart_image (t : Torus d) {E : Set (Vec d)} (hE : MeasurableSet E) :
    MeasurableSet ((fun u => project d u + t) '' E) := by
  have h : (fun u => project d u + t) '' E =
      ⋃ g : Periods d, (fun x => (g : Vec d) + section0 d (x-t)) ⁻¹' E := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h : u - section0 d (project d u) ∈ Periods d := by
        rw [Periods, AddMonoidHom.mem_ker,map_sub,project_section,sub_self]
      exact ⟨⟨_,h⟩, by simpa using hu⟩
    · rintro ⟨g,hg⟩
      exact ⟨_,hg,by
        dsimp only
        rw [map_add,show project d g = 0 from g.property,zero_add,project_section,sub_add_cancel]⟩
  rw [h]
  exact MeasurableSet.iUnion fun _ => hE.preimage
    (measurable_const.add ((section_preserves d).measurable.comp (measurable_id.sub measurable_const)))

theorem chart_volume (t : Torus d) {E : Set (Vec d)}
    (hE : MeasurableSet E) (hi : InjOn (project d) E) :
    volume E = volume ((fun u => project d u + t) '' E) := by
  let P (u : Vec d) := project d u + t
  let F := P '' E
  have hp : MeasurePreserving P (volume.restrict (cube d)) volume :=
    (measurePreserving_add_right volume t).comp (cube_preserves d)
  rw [← lintegral_indicator_one hE, (cube_fundamental d).lintegral_eq_tsum'',
    ← lintegral_tsum (f := fun (g : Periods d) x => E.indicator (1 : Vec d → ℝ≥0∞) (g +ᵥ x)) (fun g => ((measurable_one.indicator hE).comp
      (measurable_const_vadd g)).aemeasurable),
    ← lintegral_indicator_one (chart_image t hE),
    ← hp.lintegral_comp (measurable_one.indicator (chart_image t hE))]
  apply lintegral_congr
  intro u
  have he (g : Periods d) : P (g +ᵥ u) = P u := by
    change project d ((g : Vec d)+u) + t = project d u + t
    rw [map_add,show project d g = 0 from g.property,zero_add]
  by_cases hx : P u ∈ F
  · rw [indicator_of_mem hx]
    obtain ⟨v,hv,e⟩ := hx
    have ep : project d v = project d u := add_right_cancel e
    let g : Periods d := ⟨v-u,by rw [Periods,AddMonoidHom.mem_ker,map_sub,ep,sub_self]⟩
    have eg : g +ᵥ u = v := sub_add_cancel _ _
    rw [tsum_eq_single g,eg,indicator_of_mem hv]
    · rfl
    · intro j hj
      refine indicator_of_notMem (fun h => hj ?_) _
      have hh : j +ᵥ u = v := hi h hv (add_right_cancel ((he j).trans e.symm))
      exact Subtype.ext (add_right_cancel (show (j : Vec d)+u = (g : Vec d)+u from hh.trans eg.symm))
  · rw [indicator_of_notMem hx]
    rw [← tsum_zero (α := ℝ≥0∞) (β := Periods d)]
    exact tsum_congr fun g => indicator_of_notMem (fun h => hx ⟨_,h,he g⟩) _

theorem chart_map (t : Torus d) {E : Set (Vec d)}
    (hE : MeasurableSet E) (hi : InjOn (project d) E) :
    MeasurePreserving (fun u => project d u + t) (volume.restrict E)
      (volume.restrict ((fun u => project d u + t) '' E)) := by
  let P := fun u => project d u + t
  have hp : Measurable P := (project_measurable d).add measurable_const
  refine ⟨hp, ?_⟩
  ext s hs
  have hm := hs.preimage hp
  rw [Measure.map_apply hp hs, Measure.restrict_apply hm, Measure.restrict_apply hs,
    chart_volume t (hm.inter hE) (hi.mono inter_subset_right)]
  congr 1
  exact image_preimage_inter _ _ _

/-- The projection of a pair in E × F preserves its unnormalized volume. -/
theorem chart_prod {E F : Set (Vec d)} {i j : Torus d}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hi : InjOn (project d) E)
    (hj : InjOn (project d) F) {S : Block d} (hS : MeasurableSet S) :
    volume (S ∩ (((fun u => project d u + i) '' E) ×ˢ ((fun v => project d v + j) '' F))) =
    volume ((fun z : Vec d × Vec d => (project d z.1 + i, project d z.2 + j)) ⁻¹' S ∩
      (E ×ˢ F)) := by
  have h := (chart_map i hE hi).prod (chart_map j hF hj)
  have e := h.measure_preimage hS.nullMeasurableSet
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.restrict_apply (hS.preimage h.measurable),
    Measure.restrict_apply hS] at e
  exact e.symm

lemma sumsIn_measurable {X : Type} [Add X] [MeasurableSpace X] [MeasurableAdd₂ X]
    {A B C : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    MeasurableSet (sumsIn A B C) :=
  (hA.preimage measurable_fst).inter
    ((hB.preimage measurable_snd).inter (hC.preimage (measurable_fst.add measurable_snd)))

end Corners
