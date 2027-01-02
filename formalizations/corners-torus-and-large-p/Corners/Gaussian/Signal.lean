module

public import Corners.Gaussian.Capacity

/-! # Fourier moments of the centered phase -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory ProbabilityTheory Real

def signal (x y : ℝ) := cos (2*π*(y+x/2))
def decay (v : ℝ) := exp (-(3*π^2*v)/2)

variable {v : ℝ}

lemma decay_pos (v) : 0 < decay v := exp_pos _
lemma decay_lt (hv : 0 < v) : decay v < 1 := by
  rw [decay,exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)

lemma decay_sq (v) : decay v ^ 2 = exp (-(3*π^2*v)) := by
  rw [decay,sq,← exp_add,add_halves]

lemma signal_bound (x y) : |signal x y| ≤ 1 := abs_cos_le_one _

@[fun_prop] lemma signal_cont : Continuous (Function.uncurry signal) := by
  unfold Function.uncurry signal
  fun_prop

lemma shift_period (x y) (k : ℤ) : signal x (y+k) = signal x y := by
  rw [signal,signal,show 2*π*(y+k+x/2) = 2*π*(y+x/2)+k*(2*π) by ring,cos_add_int_mul_two_pi]

lemma odd_flip {p : ℕ} (hp : Odd p) (x y) : signal (x-p) y = -signal x y := by
  rw [signal,signal,show 2*π*(y+(x-p)/2) = 2*π*(y+x/2)-p*π by ring,
    cos_sub_nat_mul_pi,hp.neg_one_pow,neg_one_mul]

lemma shift_embedding : MeasurableEmbedding shift := by
  let e : Plane ≃ᵐ Plane := {
    toFun := shift
    invFun := fun z => (z.1,z.2+z.1/2)
    left_inv := fun z => by simp [shift]
    right_inv := fun z => by simp [shift]
    measurable_toFun := shift_vol.measurable
    measurable_invFun := by
      change Measurable (fun z : Plane => (z.1,z.2+z.1/2))
      fun_prop }
  exact e.measurableEmbedding

lemma independent (v : ℝ) (f g : ℝ → ℝ) :
    (∫ z, f z.1 * g (z.2+z.1/2) ∂joint v) =
      (∫ x, f x ∂normal v) * (∫ y, g y ∂normal (3*v/4)) := by
  rw [← (shift_joint v).integral_comp shift_embedding]
  simp only [shift,sub_add_cancel]
  exact integral_prod_mul _ _

lemma marginal (v) (f : ℝ → ℝ) :
    (∫ z, f z.1 ∂joint v) = ∫ t, f t ∂normal v := by
  simpa using independent v f (fun _ => 1)

lemma normal_cos (hv : 0 < v) (t : ℝ) :
    (∫ x, cos (t*x) ∂normal v) = exp (-(v*t^2)/2) := by
  let F := fun x : ℝ => Complex.exp ((t*x : ℝ)*Complex.I)
  have hf : Integrable F (normal v) := by
    exact (integrable_const (1:ℝ)).mono' (by unfold F; fun_prop)
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have h : (∫ x, F x ∂normal v) = (exp (-(v*t^2)/2) : ℂ) := by
    have k := charFun_gaussianReal (μ := 0) (v := v.toNNReal) t
    simp only [charFun_apply_real, Complex.ofReal_zero,mul_zero,zero_mul,zero_sub] at k
    simpa [F,normal,Complex.ofReal_exp, Real.coe_toNNReal _ hv.le,neg_div] using k
  have u := integral_re hf
  rw [h] at u
  change (∫ x, (F x).re ∂normal v) = _ at u
  simp only [F,Complex.exp_ofReal_mul_I_re] at u
  exact u

lemma mean_cos (hv : 0 < v) :
    (∫ x, cos (2*π*x) ∂normal (3*v/4)) = decay v := by
  rw [normal_cos (by positivity : 0 < 3*v/4),decay]; ring_nf

lemma second_cos (hv : 0 < v) :
    (∫ x, cos (2*π*x)^2 ∂normal (3*v/4)) = (1+decay v^4)/2 := by
  have h (x : ℝ) : cos (2*π*x)^2 = (1+cos (4*π*x))/2 := by
    rw [show 4*π*x = 2*(2*π*x) by ring,cos_two_mul]
    ring
  have hi : Integrable (fun x => cos (4*π*x)) (normal (3*v/4)) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun _ => abs_cos_le_one _)
  simp_rw [h]
  rw [integral_div,integral_add (integrable_const _) hi,normal_cos (by positivity : 0 < 3*v/4),
    integral_const,probReal_univ,one_smul,decay,← exp_nat_mul]
  ring_nf

lemma integral_signal (hv : 0 < v) (u : ℝ → ℝ) :
    (∫ z, u z.1 * signal z.1 z.2 ∂joint v) = (∫ t, u t ∂normal v)*decay v := by
  rw [← mean_cos hv]
  exact independent v u (fun x => cos (2*π*x))

lemma integral_signal_sq (hv : 0 < v) (u : ℝ → ℝ) :
    (∫ z, (u z.1 * signal z.1 z.2)^2 ∂joint v) =
      (∫ t, u t ^ 2 ∂normal v)*((1+decay v^4)/2) := by
  rw [← second_cos hv]
  simp_rw [mul_pow]
  exact independent v (fun t => u t^2) (fun x => cos (2*π*x)^2)

end Corners.Gauss
