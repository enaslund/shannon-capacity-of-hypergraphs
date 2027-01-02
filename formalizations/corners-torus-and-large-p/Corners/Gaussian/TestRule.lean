module

public import Corners.Gaussian.BinaryTest

/-! # Normalized trial weights for all odd moduli -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Set Real

def predictor (P v x : ℝ) := decay v*(1-amp P v x)

def test (P v x y : ℝ) :=
  Test.weight (decay v) (predictor P v x) (signal x y)

def gain (P v : ℝ) (z : Plane) :=
  (decay v * amp P v z.1)^2/2 +
    Test.slope (decay v) (predictor P v z.1) * (signal z.1 z.2 - decay v)

variable {v P : ℝ} {p : ℕ}

lemma predict_range (hv : 0 < v) (P x) :
    predictor P v x ∈ Icc (-(decay v)) (decay v) := by
  obtain ⟨h₁,h₂⟩ := amp_range hv P x
  unfold predictor
  constructor <;> nlinarith [decay_pos v]

lemma test_lower (hv : 0 < v) (P) (z : Plane) : exp (gain P v z) ≤ test P v z.1 z.2 := by
  have h := Test.lower (decay_lt hv) (predict_range hv P z.1) (signal_bound z.1 z.2)
  rw [show decay v - predictor P v z.1 = decay v * amp P v z.1 by unfold predictor; ring] at h
  exact h

lemma test_upper (hv : 0 < v) (P x y) : test P v x y ≤ 2/(1-decay v) :=
  Test.upper (decay_lt hv) (predict_range hv P x) (signal_bound x y)

lemma test_rule (hv : 0 < v) (hp : Odd p) :
    Trial.Rule p (gaussian v) (test p v) := by
  refine Trial.of_pairs (by exact_mod_cast hp.pos) (bell hv)
    (fun x y => (exp_pos _).le.trans (test_lower hv p (x,y)))
    (fun x y k => by unfold test; rw [shift_period]) ?_ ?_
  · intro x hx y
    obtain ⟨h₁,h₂⟩ := amp_compl hv hx
    have e : predictor p v (x-p) = -predictor p v x := by
      unfold predictor
      rw [show amp p v (x-p) = 2-amp p v x by linarith]
      ring
    unfold test
    rw [e,odd_flip hp]
    apply Test.balance (decay_lt hv) (predict_range hv _ _) (u := amp p v x) rfl
    rw [h₂,show 2-amp p v x = amp p v (x-p) by linarith]
  · intro x h k y
    have a := decay_pos v
    have b := decay_lt hv
    rw [test,predictor,amp_zero h k,sub_zero,mul_one,Test.weight,div_self (by linarith),
      div_self (by linarith)]
    ring

@[fun_prop] lemma predict_meas (P v) : Measurable (predictor P v) := by
  unfold predictor
  fun_prop

lemma test_meas (P v) : Measurable (Function.uncurry (test P v)) := by
  have h := signal_cont.measurable
  change Measurable (fun z : Plane => Test.weight (decay v) (predictor P v z.1)
    (Function.uncurry signal z))
  unfold Test.weight
  fun_prop

lemma gain_expectation (hp : 0 < P) (hv : 0 < v) :
    Integrable (gain P v) (joint v) ∧
    (∫ z, gain P v z ∂joint v) = decay v ^ 2 * overlap P v / 2 := by
  let b := decay v
  let s (x) := Test.slope b (predictor P v x)
  let D (z : Plane) := amp P v z.1 ^ 2
  let A (z : Plane) := s z.1
  let C (z : Plane) := signal z.1 z.2
  have hd : Integrable D (joint v) := by
    refine (integrable_const (2^2:ℝ)).mono' (((amp_meas P v).comp measurable_fst).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [show D z = amp P v z.1 ^ 2 from rfl,norm_pow,norm_eq_abs,abs_of_nonneg (amp_range hv P _).1]
    exact pow_le_pow_left₀ (amp_range hv P _).1 (amp_range hv P _).2 2
  have ha : Integrable A (joint v) := by
    refine (integrable_const (log (1+b)-log (1-b))).mono'
      (by unfold A s Test.slope; fun_prop) ?_
    exact ae_of_all _ fun _ => Test.slope_bounds (decay_lt hv) (predict_range hv P _)
  have hc : Integrable (fun z => A z * C z) (joint v) := ha.mul_bdd
    signal_cont.measurable.aestronglyMeasurable (ae_of_all _ fun _ => signal_bound _ _)
  have e : gain P v = fun z => b^2 * D z / 2 + (A z*C z - A z*b) := by
    funext z
    simp only [gain,A,D,C,b,s]
    ring
  have hw := (hd.const_mul (b^2)).div_const 2
  have hu := ha.mul_const b
  rw [e]
  refine ⟨hw.add (hc.sub hu),?_⟩
  have d : (∫ z, D z ∂joint v) = overlap P v :=
    (marginal v (fun x => amp P v x^2)).trans (amp_moment hp hv 2 (Or.inr rfl))
  have a : (∫ z, A z*C z ∂joint v) = (∫ z, A z ∂joint v)*b := by
    change _ = (∫ z, s z.1 ∂joint v)*b
    rw [marginal]; exact integral_signal hv s
  have hsub : Integrable (fun z => A z*C z - A z*b) (joint v) := hc.sub hu
  dsimp only
  rw [integral_add hw hsub,integral_sub hc hu,integral_div,integral_const_mul,d,
    integral_mul_const,a,sub_self,add_zero]

end Corners.Gauss
