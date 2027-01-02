module

public import Corners.Trial.Integral
public import Corners.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Prod

/-! # The centered Gaussian on three coordinates summing to zero -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

abbrev Plane := ℝ × ℝ

def normal (v : ℝ) := gaussianReal 0 v.toNNReal

instance probNormal (v) : IsProbabilityMeasure (normal v) := by unfold normal; infer_instance

variable {v : ℝ}

lemma pdf (hv : 0 < v) : gaussian v = gaussianPDFReal 0 v.toNNReal := by
  ext t
  rw [gaussian,gaussianPDFReal,Real.coe_toNNReal _ hv.le,sub_zero,div_eq_inv_mul]

@[fun_prop] lemma gaussian_cont (v) : Continuous (gaussian v) := by
  unfold gaussian
  exact (by fun_prop : Continuous fun x : ℝ => exp (-(x^2)/(2*v))).div_const _

lemma bell (hv : 0 < v) : Trial.Bell (gaussian v) := by
  refine ⟨fun t => by unfold gaussian; positivity,?_,?_,?_⟩
  · intro x y h
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (by nlinarith [sq_abs x,sq_abs y,abs_nonneg x]))
      (by positivity)
  · rw [pdf hv]; exact integrable_gaussianPDFReal _ _
  · rw [pdf hv]; exact integral_gaussianPDFReal_eq_one _ (by positivity)

@[simp] lemma even (v x) : gaussian v (-x) = gaussian v x := by simp [gaussian]

lemma normal_integral (hv : 0 < v) (F : ℝ → ℝ) :
    (∫ t, F t ∂normal v) = ∫ t, gaussian v t * F t := by
  rw [normal,integral_gaussianReal_eq_integral_smul (by positivity : v.toNNReal ≠ 0),pdf hv]
  rfl

def shift (z : Plane) : Plane := (z.1,z.2-z.1/2)
def cycle (z : Plane) : Plane := (z.2,-(z.1+z.2))

lemma shift_vol : MeasurePreserving shift :=
  (MeasurePreserving.id volume).skew_product (g := fun x y : ℝ => y-x/2)
    (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_sub_right volume _).map_eq)

lemma cycle_vol : MeasurePreserving cycle := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).comp
      (measurePreserving_prod_add_swap volume volume)
  have e : cycle = (fun z : Plane => (z.2,-(z.2+z.1))) := by ext <;> simp [cycle,add_comm]
  rw [e]
  exact h

@[simp] lemma cycle_thrice (z : Plane) : cycle (cycle (cycle z)) = z := by
  ext <;> simp [cycle]

def joint (v : ℝ) := ((normal v).prod (normal (3*v/4))).map shift

lemma shift_joint (v) : MeasurePreserving shift ((normal v).prod (normal (3*v/4))) (joint v) :=
  ⟨shift_vol.measurable,rfl⟩

instance probJoint (v) : IsProbabilityMeasure (joint v) :=
  (Measure.isProbabilityMeasure_map_iff shift_vol.measurable.aemeasurable).mpr inferInstance

/-- Density in the two independent coordinates x,y. -/
def G (v : ℝ) (z : Plane) :=
  exp (-(z.1^2+z.2^2+(z.1+z.2)^2)/(3*v)) / (beta*(2*π*v))

@[fun_prop] lemma G_cont (v) : Continuous (G v) := by
  unfold G
  apply Continuous.div_const
  fun_prop

lemma G_pos (hv : 0 < v) (z) : 0 < G v z := by
  have := beta_pos
  unfold G; positivity

lemma G_shift (hv : 0 < v) (z) :
    G v (shift z) = gaussian v z.1 * gaussian (3*v/4) z.2 := by
  simp only [G,shift,gaussian,div_mul_div_comm,← exp_add]
  congr 1
  · congr 1
    field_simp
    ring
  · have e : √(2*π*(3*v/4)) = beta*√(2*π*v) := by
      have := beta_pos
      apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
      rw [← sq,mul_pow,beta_sq,sq_sqrt (by positivity)]
      ring
    rw [e,mul_left_comm (√(2*π*v)) beta,mul_self_sqrt (by positivity)]

lemma G_cycle (v) (z) : G v (cycle z) = G v z := by
  simp only [G,cycle]
  congr 4; ring

lemma weighted_map {X : Type} [MeasurableSpace X] {μ : Measure X}
    {e : X → X} (h : MeasurePreserving e μ μ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    MeasurePreserving e (μ.withDensity (fun x => f (e x))) (μ.withDensity f) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (hs.preimage h.measurable),
    withDensity_apply _ hs,h.setLIntegral_comp_preimage hs hf]

lemma joint_density (hv : 0 < v) :
    joint v = volume.withDensity (fun z => ENNReal.ofReal (G v z)) := by
  have h := weighted_map shift_vol (G_cont v).measurable.ennreal_ofReal
  apply Eq.trans _ h.map_eq
  unfold joint normal
  rw [gaussianReal_of_var_ne_zero 0 (by positivity : v.toNNReal ≠ 0),
    gaussianReal_of_var_ne_zero 0 (by positivity : (3*v/4).toNNReal ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  simp_rw [G_shift hv,ENNReal.ofReal_mul (bell hv |>.pos _).le,pdf hv,pdf (by positivity : 0 < 3*v/4)]
  rfl

lemma cycle_joint (hv : 0 < v) : MeasurePreserving cycle (joint v) (joint v) := by
  rw [joint_density hv]
  have h := weighted_map cycle_vol (G_cont v).measurable.ennreal_ofReal
  simp only [G_cycle] at h
  exact h

lemma joint_integral (hv : 0 < v) (F : Plane → ℝ) :
    (∫ z, F z ∂joint v) = ∫ z, G v z * F z := by
  rw [joint_density hv,integral_withDensity_eq_integral_toReal_smul
    (G_cont v).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (G_pos hv _).le,smul_eq_mul]

lemma cyclic (hv : 0 < v) (F : Plane → ℝ) :
    (∫ z, F (cycle z) ∂joint v) = ∫ z, F z ∂joint v := by
  apply (cycle_joint hv).integral_comp _ F
  let e : Plane ≃ᵐ Plane := ⟨⟨cycle,cycle ∘ cycle,cycle_thrice,cycle_thrice⟩,
    cycle_vol.measurable,cycle_vol.measurable.comp cycle_vol.measurable⟩
  exact e.measurableEmbedding

end Corners.Gauss
