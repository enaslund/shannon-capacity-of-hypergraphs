module

public import Shannon.Shell

@[expose] public section

/-!
# From small steps to a common dilation

A translation of the set can be cut down to a box avoiding the
fractional-part discontinuities. Only the middle point of a
progression needs to be separated from the cuts.
-/

noncomputable section
namespace Shannon
open Set MeasureTheory

lemma average_sections {T X : Type} [MeasureSpace T] [MeasureSpace X]
    [IsProbabilityMeasure (volume : Measure T)] [IsFiniteMeasure (volume : Measure X)]
    {S : Set (T × X)} (h : MeasurableSet S) :
    ∃ t, (∫ x, volume.real ((fun t => (t,x)) ⁻¹' S)) ≤ volume.real (Prod.mk t ⁻¹' S) := by
  have hf : Integrable (S.indicator (1 : T × X → ℝ)) (volume.prod volume) :=
    (integrable_const _).indicator h
  obtain ⟨t,ht⟩ := exists_integral_le hf.integral_prod_left
  rw [← integral_prod _ hf, integral_prod_symm _ hf] at ht
  have eq (x : X) : (∫ t, S.indicator (1 : T × X → ℝ) (t,x)) =
      volume.real ((fun t => (t,x)) ⁻¹' S) :=
    integral_indicator_one (h.preimage (measurable_id.prodMk measurable_const))
  simp_rw [eq] at ht
  refine ⟨t,ht.trans_eq ?_⟩
  exact integral_indicator_one (h.preimage (measurable_const.prodMk measurable_id))

variable {d q : ℕ} {η : ℝ}

lemma translated_box {K B : Set (Torus d)} (hK : MeasurableSet K) (hB : MeasurableSet B) :
    ∃ t, volume.real B * volume.real K ≤ volume.real (B ∩ (t + ·) ⁻¹' K) := by
  let S : Set (Torus d × Torus d) := Prod.snd ⁻¹' B ∩ (fun x => x.1+x.2) ⁻¹' K
  have hm : MeasurableSet S :=
    (hB.preimage measurable_snd).inter (hK.preimage (by fun_prop))
  obtain ⟨t,ht⟩ := average_sections hm
  have hh (x) : volume.real ((fun t => (t,x)) ⁻¹' S) =
      B.indicator (fun _ => volume.real K) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have he : (fun t => (t,x)) ⁻¹' S = (· + x) ⁻¹' K := by ext; simp [S,hx]
      exact he ▸ (measurePreserving_add_right volume x).measureReal_preimage hK.nullMeasurableSet
    · have he : (fun t => (t,x)) ⁻¹' S = ∅ := by ext; simp [S,hx]
      simp [he,hx]
  simp_rw [hh] at ht
  rw [integral_indicator_const _ hB,smul_eq_mul] at ht
  exact ⟨t,ht⟩

lemma short_rep {u : UnitAddCircle} (h : ‖u‖ < η) :
    ∃ r : ℝ, (r : UnitAddCircle) = u ∧ |r| < η := by
  have he := UnitAddCircle.norm_eq (x := frac u)
  rw [coe_frac] at he
  refine ⟨_,?_,he.symm.trans_lt h⟩
  have hz : (((round (frac u) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round (frac u), by rw [zsmul_eq_mul,mul_one]⟩
  rw [AddCircle.coe_sub,coe_frac,hz,sub_zero]

lemma at_middle {x y z : UnitAddCircle} (hy : frac y ∈ Ioo η (1-η))
    (e : x+z=y+y) (hs : ‖x-y‖ < η) : frac x + frac z = frac y + frac y := by
  obtain ⟨r,hr,hr'⟩ := short_rep hs
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp hr'
  have hx : frac x = frac y + r := by
    have hh : ((frac y + r : ℝ) : UnitAddCircle) = x := by
      rw [AddCircle.coe_add,coe_frac,hr]; abel
    rw [← hh,frac_coe (by constructor <;> linarith [hy.1,hy.2])]
  have hz : frac z = frac y - r := by
    have hh : ((frac y - r : ℝ) : UnitAddCircle) = z := by
      rw [AddCircle.coe_sub,coe_frac,hr]
      apply add_left_cancel (a := x)
      rw [e]
      abel
    rw [← hh,frac_coe (by constructor <;> linarith [hy.1,hy.2])]
  linarith

lemma SmallSteps.trim_in {K : Set (Torus d)} (h : SmallSteps q η K)
    (hq : 0 < q) (hK : MeasurableSet K) (hη : 0 < η) (hη' : η < 1/2) :
    ∃ (E : Set (Torus d)) (t : Torus d), MeasurableSet E ∧ Lifts q E ∧
      (∀ x ∈ E, t+x ∈ K) ∧
      (1-2*η)^d * volume.real K ≤ volume.real E := by
  let s := band (2*η) (2-2*η)
  let B : Set (Torus d) := univ.pi (fun _ => (fun x => q • x) ⁻¹' s)
  have hm : MeasurableSet s := (band_open _ _).measurableSet
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => hm.preimage (by fun_prop)
  have hs : volume.real B = (1-2*η)^d := by
    unfold B
    rw [pi_volume,(nsmul_preserves hq).measureReal_preimage hm.nullMeasurableSet]
    unfold s
    rw [band_volume (by linarith),max_eq_right (by linarith)]
    congr 1
    ring
  obtain ⟨t,ht⟩ := translated_box hK hB
  rw [hs] at ht
  refine ⟨_,t,hB.inter (hK.preimage (measurable_const.add measurable_id)),?_,fun _ hx => hx.2,ht⟩
  intro x hx y hy z hz e i
  have h₁ := h hx.2 hy.2 hz.2 (by
    change (t+x)+(t+z) = (t+y)+(t+y)
    rw [add_add_add_comm t x,add_add_add_comm t y,e])
  change ‖q • ((t+x)-(t+y))‖ < η at h₁
  rw [add_sub_add_left_eq_sub] at h₁
  apply at_middle (η := η)
  · obtain ⟨r,⟨hr,hr'⟩,he⟩ := hy.1 i (mem_univ _)
    change angle r = q • y i at he
    rw [← he,angle_apply,frac_coe (by constructor <;> linarith)]
    constructor <;> linarith
  · rw [← smul_add,← smul_add]
    exact congrArg (q • ·) (congrFun e i)
  · rw [← smul_sub]
    exact (pi_norm_lt_iff hη).mp h₁ i

theorem SmallSteps.trim {K : Set (Torus d)} (h : SmallSteps q η K)
    (hq : 0 < q) (hK : MeasurableSet K) (hη : 0 < η) (hη' : η < 1/2) :
    ∃ E : Set (Torus d), MeasurableSet E ∧ Lifts q E ∧
      (1-2*η)^d * volume.real K ≤ volume.real E := by
  obtain ⟨A,_,hA,hl,_,ha⟩ := h.trim_in hq hK hη hη'
  exact ⟨A,hA,hl,ha⟩

end Shannon
