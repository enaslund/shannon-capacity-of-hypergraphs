module

public import Corners.Asymptotic.Estimate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The hyperbolic secant integral and the expanding window -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real Set Filter Topology

lemma sech_integral :
    Integrable (fun x => 1 / cosh x) ∧ (∫ x, 1 / cosh x) = π := by
  let F x := 2 * arctan (exp x)
  have d (x) : HasDerivAt F (1/cosh x) x := by
    convert! ((hasDerivAt_arctan (exp x)).comp x (hasDerivAt_exp x)).const_mul 2 using 1
    rw [cosh_eq,exp_neg]
    field_simp
    ring
  have hl : Tendsto F atBot (𝓝 0) := by
    simpa [F,Function.comp_def] using
      (((continuous_arctan.tendsto 0).comp tendsto_exp_atBot).const_mul 2)
  have hu : Tendsto F atTop (𝓝 π) := by
    simpa [F,Function.comp_def,show 2*(π/2) = π by ring] using
      (((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_exp_atTop).const_mul 2)
  have hc : Continuous (fun x => 1/cosh x) := continuous_const.div continuous_cosh
    (fun _ => (cosh_pos _).ne')
  have hi : Integrable (fun x => 1/cosh x) := by
    apply integrable_of_intervalIntegral_norm_tendsto π
      (fun i => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
    have e (y : ℝ) : (∫ x in -y..y, ‖1/cosh x‖) = F y - F (-y) := by
      simp_rw [norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (cosh_pos _).le)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ _ => d _) (hc.intervalIntegrable _ _)
    simp only [id,e]
    simpa [Function.comp_def] using hu.sub (hl.comp tendsto_neg_atTop_atBot)
  exact ⟨hi, by simpa using integral_of_hasDerivAt_of_tendsto d hi hl hu⟩

def window (t P : ℝ) :=
  ∫ x in -(2*t*P)..2*t*P, exp (-(x^2)/(4*t*P)) / cosh x

theorem window_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (window t) atTop (𝓝 π) := by
  let W (P : ℝ) := (Ioc (-(2*t*P)) (2*t*P)).indicator
    (fun x => exp (-(x^2)/(4*t*P)) / cosh x)
  have hm (P : ℝ) : Measurable (W P) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioc
  have ht' := tendsto_id.atTop_mul_const (show 0 < 2*t by positivity)
  have hg : ∀ᶠ P : ℝ in atTop, ∀ᵐ x, ‖W P x‖ ≤ 1/cosh x := by
    filter_upwards [eventually_gt_atTop 0] with P hP
    filter_upwards with x
    unfold W
    by_cases e : x ∈ Ioc (-(2*t*P)) (2*t*P)
    · rw [indicator_of_mem e,norm_eq_abs,abs_of_nonneg (div_nonneg
        (exp_pos _).le (cosh_pos _).le)]
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
          (cosh_pos _).le
    · rw [indicator_of_notMem e,norm_zero]
      exact one_div_nonneg.mpr (cosh_pos _).le
  have hw (x : ℝ) : Tendsto (fun P => W P x) atTop (𝓝 (1/cosh x)) := by
    have e : Tendsto (fun P : ℝ => -(x^2)/(4*t*P)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    have k := e.rexp.div_const (cosh x)
    rw [exp_zero] at k
    refine k.congr' ?_
    filter_upwards [ht'.eventually (eventually_gt_atTop |x|)] with P hP
    have h : |x| < 2*t*P := by rw [mul_comm (2*t)]; exact hP
    exact (indicator_of_mem (show x ∈ Ioc (-(2*t*P)) (2*t*P) from
      ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩) (fun u => exp (-(u^2)/(4*t*P)) / cosh u)).symm
  have k := tendsto_integral_filter_of_dominated_convergence _ (F := W)
    (Eventually.of_forall fun P => (hm P).aestronglyMeasurable) hg sech_integral.1
    (ae_of_all _ hw)
  rw [sech_integral.2] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with P hP
  unfold W window
  rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le
    (neg_le_self (by positivity : 0 ≤ 2*t*P))]

end Corners.Gauss
