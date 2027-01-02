module

public import Corners.Asymptotic.Linear

/-!
# Exponential suppression of the mixed terms

The smaller density of a lift pair absorbs its amplitude. Each affected
coordinate then contributes at most twice the Gaussian factor at P/2.
-/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real Set

variable {P v : ℝ}

lemma damp (hp : 0 < P) (hv : 0 < v) (x) :
    amp P v x * exp (-(x^2)/(3*v)) ≤ 2 * exp (-(P^2)/(12*v)) := by
  have h (u : ℝ) : gaussian v u * exp (x^2/(6*v)) * √(2*π*v) =
      exp (-(u^2)/(2*v) + x^2/(6*v)) := by
    rw [gaussian,exp_add]; field_simp
  rcases le_total (P/2) |x| with hx|hx
  · apply mul_le_mul (amp_range hv _ _).2 _ (exp_pos _).le (by norm_num)
    rw [exp_le_exp]
    field_simp
    nlinarith [sq_abs x]
  have he : amp P v x * gaussian v x ≤ 2 * gaussian v (P/2) := by
    have k := (bell hv).dec (P/2) (P-|x|) (by
      rw [abs_of_nonneg (by positivity : 0 ≤ P/2),
        abs_of_nonneg (by linarith : 0 ≤ P-|x|)]; linarith)
    have := (bell hv).pos (P/2)
    have := (bell hv).pos (P-|x|)
    have := (bell hv).pos x
    unfold amp
    split
    · field_simp
      nlinarith
    · rw [zero_mul]; positivity
  have k := mul_le_mul_of_nonneg_right he (show 0 ≤ exp (x^2/(6*v))*√(2*π*v) by positivity)
  rw [mul_assoc (amp P v x),mul_assoc 2 (gaussian v (P/2)),← mul_assoc (gaussian v x),← mul_assoc (gaussian v (P/2)),h,h,
    show -(x^2)/(2*v) + x^2/(6*v) = -(x^2)/(3*v) by ring] at k
  apply k.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  field_simp
  nlinarith [sq_abs x,abs_nonneg x]

def mixed (P v : ℝ) (z : Plane) := |D P v z * D P v (cycle z)|

def cap (P v : ℝ) := 4 * exp (-(P^2)/(6*v)) / (beta*(2*π*v))

lemma mixed_bound (hp : 0 < P) (hv : 0 < v) (z : Plane) :
    G v z * mixed P v z ≤
      (Icc (-P) P ×ˢ Icc (-P) P).indicator (fun _ => cap P v) z := by
  by_cases hz : z ∈ Icc (-P) P ×ˢ Icc (-P) P
  · rw [indicator_of_mem hz,mixed,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (D_le hv P z) (D_le hv P (cycle z)) (abs_nonneg _) (amp_range hv P _).1) (G_pos hv z).le)
    have a := (amp_range hv P z.1).1
    have b := (amp_range hv P z.2).1
    have k := mul_le_mul (damp hp hv z.1) (damp hp hv z.2) (by positivity) (by positivity)
    change G v z * (amp P v z.1 * amp P v z.2) ≤ cap P v
    rw [G,cap,div_mul_eq_mul_div]
    have := beta_pos
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (exp (-(z.1^2)/(3*v)) * exp (-(z.2^2)/(3*v))) * (amp P v z.1 * amp P v z.2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← exp_add, exp_le_exp]
        field_simp
        nlinarith [sq_nonneg (z.1+z.2)]
      _ ≤ _ := by
        rw [show 4*exp (-(P^2)/(6*v)) =
            (2*exp (-(P^2)/(12*v)))*(2*exp (-(P^2)/(12*v))) by
              rw [mul_mul_mul_comm,← exp_add,show -(P^2)/(12*v) + -(P^2)/(12*v) =
                -(P^2)/(6*v) by ring]; ring]
        convert! k using 1; ring
  · rw [indicator_of_notMem hz]
    have h (u : Plane) (hu : u.1 ∉ Icc (-P) P) : D P v u = 0 := by
      rw [D,amp_zero (fun h => hu ⟨by linarith [h.1],h.2.le⟩)
        (fun h => hu ⟨h.1.le,by linarith [h.2]⟩),zero_mul]
    by_cases e : z.1 ∈ Icc (-P) P
    · have ht : (cycle z).1 ∉ Icc (-P) P := fun h => hz ⟨e,h⟩
      simp [mixed,h _ ht]
    · simp [mixed,h z e]

lemma mixed_int (hv : 0 < v) (P) : Integrable (mixed P v) (joint v) := by
  exact ((D_int hv P).mul_bdd ((D_meas _ _).comp cycle_vol.measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => D_bound hv _ _)).abs

theorem mixed_mean (hp : 0 < P) (hv : 0 < v) :
    (∫ z, mixed P v z ∂joint v) ≤ (2*P)^2 * cap P v := by
  let B := Icc (-P) P ×ˢ Icc (-P) P
  have hm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hb : volume B ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hg : Measurable (fun z => G v z * mixed P v z) := by
    have h : Measurable (mixed P v) := by
      exact continuous_abs.measurable.comp ((D_meas _ _).mul ((D_meas _ _).comp cycle_vol.measurable))
    exact (G_cont v).measurable.mul h
  have hh : Integrable (B.indicator fun _ => cap P v) :=
    (integrableOn_const hb).integrable_indicator hm
  have hi : Integrable (fun z => G v z * mixed P v z) :=
    hh.mono' hg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (G_pos hv _).le (show 0 ≤ mixed P v z from abs_nonneg _))]
      exact mixed_bound hp hv z)
  rw [joint_integral hv]
  apply (integral_mono hi hh (mixed_bound hp hv)).trans
  rw [integral_indicator_const _ hm,smul_eq_mul]
  unfold B
  rw [Measure.volume_eq_prod, measureReal_prod_prod,volume_real_Icc,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

end Corners.Gauss
