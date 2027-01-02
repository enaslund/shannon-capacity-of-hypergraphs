module

public import Corners.Riesz.Line

/-! # Steiner symmetrization in a prescribed direction -/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory Ball
open scoped ENNReal

variable {d n : ℕ} {R : ℝ}

lemma ball : Region (disk d R) := ⟨disk_meas,disk_fin⟩

/-- A volume-preserving system of orthogonal coordinates. -/
structure Axis (n : ℕ) where
  f : ℝ × Vec n ≃ᵐ Vec (n+1)
  mp : MeasurePreserving f
  add : ∀ x y, f (x+y) = f x + f y
  sq : ∀ z, rad (f z)^2 = z.1^2 + rad z.2^2

lemma align (w : Vec (n+1)) : ∃ a : Axis n, a.f (rad w,0) = w := by
  obtain ⟨f,h,ha,e,hs⟩ := rotation w
  exact ⟨⟨f,h,ha,hs⟩,e⟩

namespace Axis
variable (a : Axis n) {A B C : Set (Vec (n+1))}

def cut (A : Set (Vec (n+1))) (z : Vec n) := (fun t => a.f (t,z)) ⁻¹' A

def center (A : Set (Vec (n+1))) :=
  a.f.symm ⁻¹' {p | p.1 ∈ segment (volume.real (a.cut A p.2))}

lemma cut_meas (hA : MeasurableSet A) (z : Vec n) : MeasurableSet (a.cut A z) :=
  hA.preimage (a.f.measurable.comp (measurable_id.prodMk measurable_const))

lemma center_meas (hA : MeasurableSet A) : MeasurableSet (a.center A) := by
  have h : Measurable (fun z => volume.real (a.cut A z)) :=
    (measurable_measure_prodMk_right (μ := volume) (hA.preimage a.f.measurable)).ennreal_toReal
  exact ((measurableSet_lt ((h.comp measurable_snd).neg.div_const 2) measurable_fst).inter
    (measurableSet_le measurable_fst ((h.comp measurable_snd).div_const 2))).preimage a.f.symm.measurable

lemma cut_center (A : Set (Vec (n+1))) (z : Vec n) :
    a.cut (a.center A) z = segment (volume.real (a.cut A z)) := by
  ext t
  simp [cut,center]

lemma cut_bound (bA : A ⊆ disk _ R) (z : Vec n) : a.cut A z ⊆ Icc (-R) R := by
  intro t ht
  have h : rad (a.f (t,z)) ≤ R := bA ht
  have e := a.sq (t,z)
  exact abs_le.mp (by nlinarith [sq_abs t,rad_nn (a.f (t,z)),sq_nonneg (rad z)])

lemma cut_region (hA : MeasurableSet A) (bA : A ⊆ disk _ R) (z : Vec n) :
    Region (a.cut A z) :=
  ⟨a.cut_meas hA z,((measure_mono (a.cut_bound bA z)).trans_lt measure_Icc_lt_top).ne⟩

lemma center_bound (hr : 0 ≤ R) (bA : A ⊆ disk _ R) : a.center A ⊆ disk _ R := by
  intro x
  obtain ⟨⟨t,z⟩,rfl⟩ := a.f.surjective x
  change t ∈ a.cut (a.center A) z → rad (a.f (t,z)) ≤ R
  rw [cut_center]
  rintro ⟨l,h⟩
  let u := R^2 - rad z^2
  have s : a.cut A z ⊆ Icc (-Real.sqrt u) (Real.sqrt u) := by
    intro y hy
    have b : rad (a.f (y,z)) ≤ R := bA hy
    apply abs_le.mp
    apply Real.le_sqrt_of_sq_le
    dsimp [u]
    nlinarith [sq_abs y,a.sq (y,z),rad_nn (a.f (y,z))]
  have m := measureReal_mono (μ := volume) s measure_Icc_lt_top.ne
  rw [Real.volume_real_Icc,max_eq_left (by linarith [Real.sqrt_nonneg u])] at m
  have pos : 0 < Real.sqrt u := by linarith
  have e : Real.sqrt u ^ 2 = R^2 - rad z^2 := Real.sq_sqrt (Real.sqrt_pos.mp pos).le
  nlinarith [a.sq (t,z),show 0 ≤ (Real.sqrt u-t)*(Real.sqrt u+t) from
    mul_nonneg (by linarith) (by linarith)]

lemma slices (hA : MeasurableSet A) :
    volume A = ∫⁻ z, volume (a.cut A z) := by
  rw [← a.mp.measure_preimage hA.nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_apply_symm (hA.preimage a.f.measurable)]
  rfl

lemma center_volume (hA : MeasurableSet A) (bA : A ⊆ disk _ R) :
    volume (a.center A) = volume A := by
  rw [a.slices (a.center_meas hA),a.slices hA]
  refine lintegral_congr fun z => ?_
  rw [cut_center]
  exact (ENNReal.toReal_eq_toReal_iff' (segment_region _).fin (a.cut_region hA bA z).fin).mp
    (length_segment measureReal_nonneg)

lemma interlace {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W] (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) (σ : Measure W) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun p : (X × Y) × (Z × W) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h := ((measurePreserving_prodAssoc ρ ν σ).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ))).comp
    ((measurePreserving_prodAssoc ν ρ σ).symm _)
  exact ((measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm _).comp
    (((MeasurePreserving.id μ).prod h).comp (measurePreserving_prodAssoc μ ν (ρ.prod σ)))

lemma slice_triples (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    volume (sumsIn A B C) = ∫⁻ z : Vec n × Vec n,
      volume (sumsIn (a.cut A z.1) (a.cut B z.2) (a.cut C (z.1+z.2))) := by
  have h := (a.mp.prod a.mp).comp (interlace volume volume volume volume)
  have m := sumsIn_measurable hA hB hC
  rw [Measure.volume_eq_prod,← h.measure_preimage m.nullMeasurableSet,Measure.prod_apply_symm (m.preimage h.measurable)]
  refine lintegral_congr fun z => congrArg volume ?_
  ext p
  simp [cut,sumsIn,← a.add,Prod.mk_add_mk]

lemma center_triples (hr : 0 ≤ R)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (bA : A ⊆ disk _ R) (bB : B ⊆ disk _ R) (bC : C ⊆ disk _ R) :
    volume (sumsIn A B C) ≤ volume (sumsIn (a.center A) (a.center B) (a.center C)) := by
  rw [a.slice_triples hA hB hC,a.slice_triples (a.center_meas hA) (a.center_meas hB)
    (a.center_meas hC)]
  refine lintegral_mono fun z => ?_
  simp only [cut_center]
  exact line (a.cut_region hA bA _) (a.cut_region hB bB _) (a.cut_region hC bC _)
    (a.cut_bound bA _) (a.cut_bound bB _) hr

end Axis
end Corners.Riesz
