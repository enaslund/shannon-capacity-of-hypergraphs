module

public import Corners.Hex.Area

/-! # Integrating the overlap over one of the six sectors -/

@[expose] public section
noncomputable section
namespace Corners.Hex
open Set MeasureTheory Riesz Gauss

/-- The strict inequality on the first coordinate breaks ties on the axes. -/
def D := {z : Plane | 0 < z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

lemma sector_meas : MeasurableSet D := by unfold D; measurability

lemma sub : D ⊆ K := by
  simp only [subset_def,D,K,mem_ofPred_eq,abs_le]
  grind

def P (z : Plane) := (2-z.1)*(2-z.2)-1

lemma row (a : ℝ) :
    (∫ b, D.indicator P (a,b)) =
      (Ioc (0:ℝ) 1).indicator (fun x => 2-5/2*x+x^3/2) a := by
  by_cases h : a ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h]
    have he : (fun b => D.indicator P (a,b)) =
        (Icc 0 (1-a)).indicator (fun b => (2-a)*(2-b)-1) := by
      ext b
      simp [indicator, D, P, h.1, mem_Icc, le_sub_iff_add_le']
    rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr h.2)]
    let F (b : ℝ) := (2-a)*(2*b-b^2/2)-b
    have d (x : ℝ) : HasDerivAt F ((2-a)*(2-x)-1) x := by
      convert! ((((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).div_const 2)).const_mul
        (2-a)).sub (hasDerivAt_id' x) using 1
      norm_num
    have hc : Continuous (fun x : ℝ => (2-a)*(2-x)-1) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (hc.intervalIntegrable _ _)]
    unfold F
    ring
  · have hn (b : ℝ) : (a,b) ∉ D := by simp [D,mem_Ioc] at *; grind
    simp [indicator_of_notMem h,indicator_of_notMem (hn _)]

lemma sector_area : volume.real (sumsIn D K K) = 7/8 := by
  have he : (fun x => volume.real (Prod.mk x ⁻¹' sumsIn D K K)) = D.indicator P := by
    ext x
    by_cases h : x ∈ D
    · rw [indicator_of_mem h,show Prod.mk x ⁻¹' sumsIn D K K = overlap x by
        ext; simp [overlap,sumsIn,h]]
      exact area_overlap h.1.le h.2.1 h.2.2
    · simp [indicator_of_notMem h,show Prod.mk x ⁻¹' sumsIn D K K = ∅ by ext; simp [sumsIn,h]]
  have hi : Integrable (D.indicator P) := by
    have hc : Continuous P := by unfold P; fun_prop
    apply IntegrableOn.integrable_indicator _ sector_meas
    refine (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))).mono_set ?_
    simp only [subset_def,D,mem_prod,mem_Icc,mem_ofPred_eq]
    grind
  rw [Ball.slices ((region.sub sector_meas sub).tri region region.meas),he,
    Measure.volume_eq_prod,integral_prod _ hi]
  simp_rw [row]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  let F (x : ℝ) := 2*x-5/4*x^2+x^4/8
  have d (x : ℝ) : HasDerivAt F (2-5/2*x+x^3/2) x := by
    convert! (((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul
      (5/4))).add ((hasDerivAt_pow 4 x).div_const 8) using 1
    norm_num
    ring
  have hc : Continuous (fun x : ℝ => 2-5/2*x+x^3/2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (hc.intervalIntegrable _ _)]
  norm_num [F]

end Corners.Hex
