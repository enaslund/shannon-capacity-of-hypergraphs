module

public import Corners.Asymptotic.Scale

/-! # The leading coefficient for large odd moduli -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real Filter Topology

def prefactor (P : ℝ) :=
  beta * profile (decay (P/(8*speed))) * window speed P / √(π*speed) -
    13824*speed/π * (P^(3/2:ℝ)*exp (-(speed/3)*P))

lemma decay_limit : Tendsto (fun P : ℝ => decay (P/(8*speed))) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < speed/2 by have := speed_pos; positivity))
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,id,decay_scaled]
  ring_nf

lemma profile_limit : Tendsto profile (𝓝 0) (𝓝 6) := by
  have h : ContinuousAt profile 0 := by
    unfold profile coeff
    fun_prop (disch := norm_num)
  rw [show (6:ℝ) = profile 0 by norm_num [profile,coeff]]
  exact h.tendsto

lemma prefactor_limit :
    Tendsto prefactor atTop (𝓝 (6 * √3 / (6:ℝ)^(1/4:ℝ))) := by
  have h := (((profile_limit.comp decay_limit).const_mul beta).mul
    (window_limit speed_pos)).div_const (√(π*speed))
  have k := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3/2) (speed/3)
    (by have := speed_pos; positivity)).const_mul (13824*speed/π)
  have t := h.sub k
  rw [constant_eq,mul_zero,sub_zero] at t
  exact t

lemma scaled_estimate {p : ℕ} (hp : Odd p) (h : 6*decay (p/(8*speed)) ≤ 1/4) :
    beta + prefactor p * exp (-(π*√(3/2)) * p) / √(p:ℝ) ≤ ratio p := by
  have hP : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ht := speed_pos
  have hb := beta_pos
  apply le_trans _ (estimate hp (by positivity) h)
  have e : decay (p/(8*speed))^2 = exp (-(speed*p)) := by
    rw [decay_scaled,sq,← exp_add,add_halves]
  rw [e,overlap_scaled ht hP,cap_scaled ht hP,← speed_eq,
    show -(2*speed)*(p:ℝ) = -(speed*p) + -(speed*p) by ring,exp_add,prefactor,
    show (p:ℝ)^(3/2:ℝ) = p*√(p:ℝ) by
      rw [show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add hP,rpow_one,sqrt_eq_rpow]]
  apply le_of_eq
  field_simp
  ring

theorem large_prime {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ (p : ℕ) in primes, beta + (6 * √3 / (6:ℝ)^(1/4:ℝ) - ε) *
      exp (-(π*√(3/2))*p) / √(p:ℝ) ≤ ratio p := by
  have h := (prefactor_limit.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (lt_mem_nhds (sub_lt_self _ he))
  have k := ((decay_limit.const_mul 6).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (gt_mem_nhds (by norm_num : (6:ℝ)*0 < 1/4))
  have t : primes ≤ atTop := inf_le_left
  filter_upwards [ev_prime,(eventually_gt_atTop 2).filter_mono t,h.filter_mono t,
    k.filter_mono t] with p hp hp' hl hu
  have ho := Nat.odd_iff.mpr <| (hp.eq_two_or_odd).resolve_left hp'.ne'
  apply le_trans _ (scaled_estimate ho hu.le)
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl.le
    (exp_pos _).le) (sqrt_nonneg _)) _

end Corners.Gauss
