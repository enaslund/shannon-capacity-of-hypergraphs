module

public import Corners.Lattice.Domain

/-! # Probability of a sum in a fundamental domain -/

public section
noncomputable section
namespace Corners
open MeasureTheory Set

variable {d : ℕ} {a b c : Torus d → Vec d}

lemma normalized_linear (L : Vec d ≃L[ℝ] Vec d) (A B C : Set (Vec d)) :
    volume.real (sumsIn (L '' A) (L '' B) (L '' C)) / volume.real (L '' A) ^ 2 =
      volume.real (sumsIn A B C) / volume.real A ^ 2 := by
  have h : sumsIn (L '' A) (L '' B) (L '' C) = L.prodCongr L '' sumsIn A B C := by
    rw [L.image_eq_preimage_symm,L.image_eq_preimage_symm,L.image_eq_preimage_symm,
      (L.prodCongr L).image_eq_preimage_symm]
    ext ⟨x,y⟩
    change L.symm x ∈ A ∧ L.symm y ∈ B ∧ L.symm (x+y) ∈ C ↔
      L.symm x ∈ A ∧ L.symm y ∈ B ∧ L.symm x + L.symm y ∈ C
    rw [map_add]
  let f := L.toLinearEquiv.toLinearMap
  have hdet : LinearMap.det (L.prodCongr L).toLinearEquiv.toLinearMap =
      LinearMap.det f * LinearMap.det f := LinearMap.det_prodMap f f
  have hn : LinearMap.det f ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) volume
  have ht := Measure.addHaar_image_continuousLinearEquiv
    volume (L.prodCongr L) (sumsIn A B C)
  rw [h,measureReal_def,ht,hdet]
  simp only [measureReal_def,Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  change |LinearMap.det f| * |LinearMap.det f| * _ / (|LinearMap.det f| * _) ^ 2 = _
  rw [mul_pow,← sq,mul_div_mul_left _ _ (by positivity)]

lemma gamma_linear (L : Vec d ≃L[ℝ] Vec d) (K : Set (Vec d)) :
    gamma (L '' K) = gamma K :=
  normalized_linear L K K K

lemma Lift.section_id (ha : Lift 1 a) (x : Torus d) : project d (a x) = x :=
  funext fun i => (ha.2.2 x i).trans (one_smul _ _)

lemma Lift.range_info (ha : Lift 1 a) :
    MeasurableSet (range a) ∧ BijOn (project d) (range a) univ := by
  constructor
  · have e : range a = {u | a (project d u) = u} := by
      ext u
      constructor
      · rintro ⟨v,rfl⟩
        exact congrArg a (ha.section_id v)
      · exact fun hu => ⟨_,hu⟩
    rw [e]
    exact measurableSet_eq_fun (ha.1.comp (project_measurable d)) measurable_id
  · refine ⟨mapsTo_univ _ _,?_,fun x _ => ⟨a x,mem_range_self _,ha.section_id _⟩⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    rw [ha.section_id,ha.section_id] at h
    rw [h]

lemma Lift.domain_info (ha : Lift 1 a) : Tiles (range a) ∧ volume (range a) = 1 := by
  obtain ⟨hm,hb⟩ := ha.range_info
  refine ⟨⟨ContinuousLinearEquiv.refl ℝ _,hm,?_,hb⟩,?_⟩
  · obtain ⟨M,hM⟩ := ha.2.1
    refine ⟨max M 0,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun i =>
      (Real.norm_eq_abs _).trans_le ((hM x i).trans (le_max_left _ _))
  · simpa [hb.image_eq] using chart_volume 0 hm hb.injOn

/-- For different sections the incidence integral has three different domains. -/
lemma section_triples (ha : Lift 1 a) (hb : Lift 1 b) (hc : Lift 1 c) :
    volume {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
      volume (sumsIn (range a) (range b) (range c)) := by
  let S : Block d := {z | a z.1 + b z.2 = c (z.1+z.2)}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((ha.1.comp measurable_fst).add (hb.1.comp measurable_snd))
    (hc.1.comp (measurable_fst.add measurable_snd))
  obtain ⟨ma,ia⟩ := ha.range_info
  obtain ⟨mb,ib⟩ := hb.range_info
  have t := chart_prod (i := 0) (j := 0) ma mb ia.injOn ib.injOn hS
  simp only [add_zero,ia.image_eq,ib.image_eq,univ_prod_univ,inter_univ] at t
  refine t.trans (congrArg volume ?_)
  ext ⟨x,y⟩
  constructor
  · rintro ⟨h,⟨x,rfl⟩,⟨y,rfl⟩⟩
    refine ⟨mem_range_self _,mem_range_self _,x+y,?_⟩
    simpa [S,ha.section_id,hb.section_id] using h.symm
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,t,ht⟩
    refine ⟨?_,mem_range_self _,mem_range_self _⟩
    have f := congrArg (project d) ht
    rw [map_add,hc.section_id,ha.section_id,hb.section_id] at f
    simpa [S,f,ha.section_id,hb.section_id] using ht.symm

end Corners
