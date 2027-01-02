module

public import Corners.Asymptotic.Sech

/-! # Evaluating the overlap at variance P/(8t) -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real Set Filter Topology

variable {t P : ℝ}

lemma cross_scaled (ht : 0 < t) (hp : 0 < P) (u : ℝ) :
    cross P (P/(8*t)) u =
      (2 * exp (-(t*P)) / √(2*π*(P/(8*t)))) *
        (exp (-((4*t*u-2*t*P)^2)/(4*t*P)) / cosh (4*t*u-2*t*P)) := by
  let x := 4*t*u-2*t*P
  let A := exp (-(t*P)) * exp (-(x^2)/(4*t*P)) / √(2*π*(P/(8*t)))
  have ha : 0 < A := by unfold A; positivity
  have e : gaussian (P/(8*t)) u = A * exp (-x) := by
    unfold A gaussian
    rw [div_mul_eq_mul_div,← exp_add,← exp_add]
    congr 2
    unfold x
    field_simp
    ring
  have e' : gaussian (P/(8*t)) (u-P) = A * exp x := by
    unfold A gaussian
    rw [div_mul_eq_mul_div,← exp_add,← exp_add]
    congr 2
    unfold x
    field_simp
    ring
  rw [cross,e,e']
  calc
    _ = 2*A/cosh x := by
      rw [cosh_eq,exp_neg]
      field_simp
      ring
    _ = _ := by unfold A x; ring

theorem overlap_scaled (ht : 0 < t) (hp : 0 < P) :
    overlap P (P/(8*t)) =
      exp (-(t*P)) / (√(π*t) * √P) * window t P := by
  let f (x : ℝ) := exp (-(x^2)/(4*t*P)) / cosh x
  have e : √(π*t) * √P = 2*t * √(2*π*(P/(8*t))) := by
    rw [← sqrt_mul (by positivity)]
    apply (sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    rw [← sq,mul_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  unfold overlap
  simp_rw [cross_scaled ht hp]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub f (by positivity : 4*t ≠ 0) (2*t*P),smul_eq_mul,
    mul_zero,zero_sub,show 4*t*P-2*t*P = 2*t*P by ring,e]
  change _ * (_ * window t P) = _
  ring

def speed := π * √6 / 4

lemma speed_pos : 0 < speed := by unfold speed; positivity

lemma speed_sq : speed^2 = 3 * π^2 / 8 := by
  rw [speed,div_pow,mul_pow,sq_sqrt (by norm_num)]; ring

lemma speed_eq : 2*speed = π*√(3/2) := by
  have e : √((3:ℝ)/2) = √6/2 := by
    apply (sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).mpr
    rw [← sq,div_pow,sq_sqrt (by norm_num)]
    norm_num
  rw [speed,e]; ring

lemma decay_scaled (P : ℝ) : decay (P/(8*speed)) = exp (-(speed*P)/2) := by
  have h := speed_pos
  rw [decay]
  congr 1
  field_simp
  rw [speed_sq]; ring

lemma cap_scaled (ht : 0 < t) (hp : 0 < P) :
    cap P (P/(8*t)) =
      16*t/(beta*π*P) * (exp (-(t*P))*exp (-(t/3)*P)) := by
  have := beta_pos
  rw [cap,← exp_add,show -(P^2)/(6*(P/(8*t))) = -(t*P) + -(t/3)*P by field_simp; ring]
  field_simp
  ring

lemma constant_eq :
    beta * 6 * π / √(π*speed) = 6 * √3 / (6:ℝ)^(1/4:ℝ) := by
  have h : √(π*speed) = π * √(√6) / 2 := by
    apply (sqrt_eq_iff_mul_self_eq (by have := speed_pos; positivity) (by positivity)).mpr
    rw [← sq,div_pow,mul_pow,sq_sqrt (by positivity),speed]
    ring
  rw [h,show (6:ℝ)^(1/4:ℝ) = √(√6) by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (by norm_num)]; norm_num, beta]
  field_simp

end Corners.Gauss
