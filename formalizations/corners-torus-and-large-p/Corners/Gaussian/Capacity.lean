module

public import Corners.Gaussian.Plane

/-! # A Gaussian expectation as a lower bound for the normalized capacity -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory ProbabilityTheory Real Set

variable {v : ℝ} {p : ℕ} {r : ℝ → ℝ → ℝ}

lemma G_mix (hv : 0 < v) (z : Plane) :
    mix (gaussian v z.1) (gaussian v z.2) (gaussian v (-(z.1+z.2))) = beta * G v z := by
  have h := bell hv
  have hn := mul_nonneg (mul_nonneg (h.pos z.1).le (h.pos z.2).le) (h.pos (-(z.1+z.2))).le
  have hp := beta_pos
  apply (Odd.strictMono_pow (show Odd 3 by decide)).injective
  dsimp only
  rw [mix,← rpow_mul_natCast hn,show (2/3:ℝ)*(↑(3:ℕ)) = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,G,← mul_div_assoc, mul_div_mul_left _ _ hp.ne', even]
  simp only [gaussian,div_mul_div_comm,← exp_add,div_pow,← exp_nat_mul]
  congr 1
  · congr 1
    push_cast
    field_simp
    ring
  · rw [show ∀ a : ℝ, (a*a*a)^2=(a^2)^3 from fun a => by ring, sq_sqrt (by positivity)]

def tilted (r : ℝ → ℝ → ℝ) (z : Plane) :=
  mix (r z.1 z.2) (r (cycle z).1 (cycle z).2) (r (cycle (cycle z)).1 (cycle (cycle z)).2)

lemma tilted_eq (r : ℝ → ℝ → ℝ) (z : Plane) : tilted r z =
    mix (r z.1 z.2) (r z.2 (-(z.1+z.2))) (r (-(z.1+z.2)) z.1) := by
  simp [tilted,cycle]

lemma density_eq (hv : 0 < v) (hr : Trial.Rule p (gaussian v) r) (z : Plane) :
    Trial.density (gaussian v) r z = beta * (G v z * tilted r z) := by
  have hp := (bell hv).pos
  rw [Trial.density,mix_mul (hp _).le (hp _).le (hp _).le (hr.nn _ _) (hr.nn _ _) (hr.nn _ _),
    G_mix hv,tilted_eq,mul_assoc]

lemma density_meas (hv : 0 < v) (hr : Trial.Rule p (gaussian v) r)
    (hm : AEMeasurable (Function.uncurry r)) :
    AEMeasurable (Trial.density (gaussian v) r) := by
  have c := cycle_vol.quasiMeasurePreserving
  have t : AEMeasurable (tilted r) :=
    ((hm.mul (hm.comp_quasiMeasurePreserving c)).mul
      (hm.comp_quasiMeasurePreserving (c.comp c))).pow_const _
  rw [funext (density_eq hv hr)]
  exact aemeasurable_const.mul ((G_cont v).measurable.aemeasurable.mul t)

lemma capacity (hp : 0 < p) (hv : 0 < v) (hr : Trial.Rule p (gaussian v) r)
    (hm : Measurable (Function.uncurry r)) :
    beta * (∫ z, tilted r z ∂joint v) ≤ ratio p := by
  have t := Trial.integral_bound hp (bell hv) hr (density_meas hv hr hm.aemeasurable)
  simp_rw [density_eq hv hr] at t
  rwa [joint_integral hv,← integral_const_mul]

lemma tilt_bound {P M : ℝ} (hr : Trial.Rule P (gaussian v) r)
    (hb : ∀ t u, r t u ≤ M) (z : Plane) : ‖tilted r z‖ ≤ M^2 := by
  have hM := (hr.nn 0 0).trans (hb 0 0)
  simp only [tilted,Real.norm_eq_abs]
  have m (x y : Plane) := mul_le_mul (hb x.1 x.2) (hb y.1 y.2) (hr.nn _ _) hM
  have h := mix_bound (hr.nn z.1 z.2) (hr.nn (cycle z).1 (cycle z).2)
    (hr.nn (cycle (cycle z)).1 (cycle (cycle z)).2)
  rw [abs_of_nonneg (mix_nonneg (hr.nn _ _) (hr.nn _ _) (hr.nn _ _))]
  linarith [m z (cycle z),m z (cycle (cycle z)),m (cycle z) (cycle (cycle z))]

lemma tilt_int {P M : ℝ} (hr : Trial.Rule P (gaussian v) r)
    (hm : Measurable (Function.uncurry r)) (hb : ∀ t u, r t u ≤ M) :
    Integrable (tilted r) (joint v) := by
  have c := cycle_vol.measurable
  have ht : Measurable (tilted r) :=
    ((hm.mul (hm.comp c)).mul (hm.comp (c.comp c))).pow_const _
  exact (integrable_const (M^2)).mono' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall (tilt_bound hr hb))

/-- Normalization is needed only for each individual class. Reflection
symmetry is unnecessary when the axes are read in cyclic order. -/
theorem normalized {M : ℝ} (hp : 0 < p) (hv : 0 < v)
    (hm : AEMeasurable (Function.uncurry r)) (hn : ∀ t a, 0 ≤ r t a) (hb : ∀ t a, r t a ≤ M)
    (hper : ∀ t a (k : ℤ), r t (a+k) = r t a)
    (he : ∀ t ∈ Ico (0:ℝ) p, ∀ a,
      ∑' k : ℤ, gaussian v (t+p*k) * r (t+p*k) a = ∑' k : ℤ, gaussian v (t+p*k)) :
    Integrable (Trial.density (gaussian v) r) ∧
    (∫ z, Trial.density (gaussian v) r z) ≤ ratio p := by
  have hf := bell hv
  have hr : Trial.Rule p (gaussian v) r := by
    refine ⟨hn,hper,fun t ht a s => ?_⟩
    rw [← he t ht a]
    have h := ((hf.series (by positivity : 0 < (p:ℝ)) t).mul_right M).of_nonneg_of_le
      (g := fun k : ℤ => gaussian v (t+p*k) * r (t+p*k) a)
      (fun _ => mul_nonneg (hf.pos _).le (hn _ _))
      (fun _ => mul_le_mul_of_nonneg_left (hb _ _) (hf.pos _).le)
    exact h.sum_le_tsum s fun _ _ => mul_nonneg (hf.pos _).le (hn _ _)
  have md := density_meas hv hr hm
  refine ⟨?_,Trial.integral_bound hp hf hr md⟩
  have hi : Integrable (G v) := by
    apply Integrable.of_integral_ne_zero
    simpa using (show (∫ z, G v z * 1) ≠ 0 by rw [← joint_integral hv (fun _ => 1)]; simp)
  refine ((hi.mul_const (M^2)).const_mul beta).mono' md.aestronglyMeasurable ?_
  filter_upwards with z
  rw [density_eq hv hr,norm_mul,norm_mul,Real.norm_of_nonneg beta_pos.le,
    Real.norm_of_nonneg (G_pos hv z).le]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tilt_bound hr hb z) (G_pos hv z).le) beta_pos.le

end Corners.Gauss
