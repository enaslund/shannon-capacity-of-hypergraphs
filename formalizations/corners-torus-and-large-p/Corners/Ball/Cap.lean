module

public import Corners.Beta
public import Corners.Ball.Lens
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The exact cap formula and its one-dimensional integral -/

@[expose] public section
noncomputable section
namespace Corners.Ball
open Set MeasureTheory Riesz Real

variable {n : ℕ} {r : ℝ}

lemma vol_empty (hr : 0 ≤ r) : vol 0 r = 1 := by
  have e : disk 0 r = univ := eq_univ_of_forall fun x => by
    change rad x ≤ r
    rw [Subsingleton.elim x 0,rad_zero]
    exact hr
  rw [vol,e,measureReal_def,Measure.volume_pi_eq_dirac 0,measure_univ,ENNReal.toReal_one]

lemma scale_unit (n : ℕ) (hr : 0 ≤ r) : vol n r = vol n 1 * r^n := by
  cases n with
  | zero => rw [vol_empty hr,vol_empty zero_le_one,pow_zero,one_mul]
  | succ n =>
    simpa only [mul_one,mul_comm] using vol_scale (Nat.succ_pos n) zero_le_one hr

def sectionArea (n : ℕ) (t : ℝ) := √(1-t^2)^n

lemma cap_volume (n : ℕ) :
    volume.real (cap n 1) = vol n 1 * ∫ t in (1/2:ℝ)..1, sectionArea n t := by
  have f := (coords_vol n).symm _
  have g := (cap_region (n := n) (r := 1)).pre f
  rw [← f.measureReal_preimage cap_region.meas.nullMeasurableSet,slices g,
    intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  let S := Prod.mk t ⁻¹' ((coords n).symm ⁻¹' cap n 1)
  change volume.real S = vol n 1 * (Icc _ _).indicator (sectionArea n) t
  by_cases ht : t ∈ Icc (1/2:ℝ) 1
  · have hp : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    have e : S = disk n (√(1-t^2)) := by
      ext z
      change (coords n).symm (t,z) ∈ cap n 1 ↔ rad z ≤ √(1-t^2)
      rw [cap_slice zero_le_one,Real.le_sqrt (rad_nn z) hp]
      constructor
      · rintro ⟨a,_⟩; linarith
      · exact fun h => ⟨by linarith,ht.1⟩
    rw [e,indicator_of_mem ht]
    exact scale_unit n (sqrt_nonneg _)
  · have e : S = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ht ?_
      obtain ⟨a,b⟩ := (cap_slice zero_le_one t z).mp hz
      exact ⟨b,by nlinarith [sq_nonneg (rad z)]⟩
    rw [e,indicator_of_notMem ht,mul_zero,measureReal_empty]

theorem formula (n : ℕ) :
    ballRatio (n+1) = 3 * vol n 1 / vol (n+1) 1 *
      ∫ t in (1/2:ℝ)..1, sectionArea n t := by
  rw [cap_ratio,cap_volume]; ring

lemma area_nn (n : ℕ) (t : ℝ) : 0 ≤ sectionArea n t := by unfold sectionArea; positivity
lemma area_int (n : ℕ) : IntervalIntegrable (sectionArea n) volume (1/2) 1 :=
  (show Continuous (sectionArea n) by unfold sectionArea; fun_prop).intervalIntegrable _ _

lemma weighted (n : ℕ) :
    ∫ t in (1/2:ℝ)..1, t * sectionArea n t = beta^(n+2) / (n+2:ℝ) := by
  let p := (n:ℝ)/2+1
  have hp : 1 ≤ p := by unfold p; simp; positivity
  let F (x : ℝ) := -(1-x^2)^p / (n+2:ℝ)
  have k : IntervalIntegrable (fun t => t * sectionArea n t) volume (1/2) 1 :=
    (show Continuous (fun t => t * sectionArea n t) by unfold sectionArea; fun_prop).intervalIntegrable _ _
  have h (x : ℝ) (hx : x ∈ uIcc (1/2:ℝ) 1) : HasDerivAt F (x * sectionArea n x) x := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    have hn : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
    have e : sectionArea n x = (1-x^2)^(p-1) := by
      rw [sectionArea,sqrt_eq_rpow,← rpow_mul_natCast hn]
      congr 1; unfold p; ring
    rw [e]
    convert! ((((hasDerivAt_pow 2 x).const_sub 1).rpow_const
      (Or.inr hp)).neg.div_const (n+2:ℝ)) using 1
    push_cast
    field_simp
    unfold p
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h k]
  have e : (1-(1/2:ℝ)^2)^p = beta^(n+2) := by
    rw [show 1-(1/2:ℝ)^2 = beta^2 by rw [beta_sq]; norm_num,
      ← Real.rpow_natCast_mul beta_pos.le,show (↑(2:ℕ):ℝ)*p = ↑(n+2:ℕ) by unfold p; push_cast; ring,
      Real.rpow_natCast]
  simp only [F,one_pow,sub_self,Real.zero_rpow (by linarith : p ≠ 0),e]
  ring

lemma area_bounds (n : ℕ) :
    beta^(n+2)/(n+2:ℝ) ≤ ∫ t in (1/2:ℝ)..1, sectionArea n t ∧
    (∫ t in (1/2:ℝ)..1, sectionArea n t) ≤ 2 * (beta^(n+2)/(n+2:ℝ)) := by
  have k : IntervalIntegrable (fun t => t * sectionArea n t) volume (1/2) 1 :=
    (show Continuous (fun t => t * sectionArea n t) by unfold sectionArea; fun_prop).intervalIntegrable _ _
  rw [← weighted,← intervalIntegral.integral_const_mul]
  have f : (1/2:ℝ) ≤ 1 := by norm_num
  exact ⟨intervalIntegral.integral_mono_on f k (area_int n)
    fun t ht => mul_le_of_le_one_left (area_nn _ _) ht.2,
    intervalIntegral.integral_mono_on f (area_int n) (k.const_mul 2)
      fun t ht => by nlinarith [area_nn n t,ht.1]⟩

end Corners.Ball
