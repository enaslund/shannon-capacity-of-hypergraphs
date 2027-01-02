module

public import Corners.Gaussian.TestRule

/-! # Strict gain for every odd modulus -/

public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real

variable {v : ℝ} {p : ℕ}

lemma jensen {F H : Plane → ℝ} (hf : Integrable F (joint v)) (hh : Integrable H (joint v))
    (h : ∀ z, exp (F z) ≤ H z) :
    exp (∫ z, F z ∂joint v) ≤ ∫ z, H z ∂joint v := by
  let M := ∫ z, F z ∂joint v
  let G (z) := exp M * (F z - M + 1)
  have hg : Integrable G (joint v) :=
    ((hf.sub (integrable_const M)).add (integrable_const (1:ℝ))).const_mul _
  have hle (z) : G z ≤ H z := by
    apply le_trans _ (h z)
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp (F z-M)) (exp_pos M).le)
    rw [← exp_add,add_sub_cancel]
  apply le_trans _ (integral_mono hg hh hle)
  have h' : Integrable (fun z => F z - M) (joint v) := hf.sub (integrable_const M)
  simp only [G,integral_const_mul,integral_add h' (integrable_const _),integral_sub hf
    (integrable_const _),integral_const,probReal_univ,one_smul,M,sub_self,zero_add,mul_one,le_refl]

lemma log_gain (hp : Odd p) (hv : 0 < v) :
    decay v ^ 2 * overlap p v ≤ log (ratio p / beta) := by
  have hp' : 0 < p := hp.pos
  have h := test_rule hv hp
  have k := capacity hp' hv h (test_meas _ _)
  let u := gain p v
  let F z := (u z + u (cycle z) + u (cycle (cycle z))) * (2/3)
  obtain ⟨hi,he⟩ := gain_expectation (show 0 < (p:ℝ) by positivity) hv
  have hi' : Integrable (fun z => u (cycle z)) (joint v) :=
    (cycle_joint hv).integrable_comp_of_integrable hi
  have hi'' : Integrable (fun z => u (cycle (cycle z))) (joint v) :=
    (cycle_joint hv).integrable_comp_of_integrable hi'
  have hm : Integrable (fun z => u z + u (cycle z)) (joint v) := hi.add hi'
  have hf : Integrable F (joint v) := (hm.add hi'').mul_const _
  have hf' : (∫ z, F z ∂joint v) = decay v^2 * overlap p v := by
    unfold F
    rw [integral_mul_const,integral_add hm hi'',integral_add hi hi',
      cyclic hv (fun z => u (cycle z)),cyclic hv u]
    unfold u
    rw [he]; ring
  have hlow (z : Plane) : exp (F z) ≤ tilted (test p v) z := by
    unfold F
    rw [exp_mul,exp_add,exp_add]
    apply rpow_le_rpow (by positivity) _ (by norm_num : (0:ℝ) ≤ 2/3)
    exact mul_le_mul (mul_le_mul (test_lower hv _ _) (test_lower hv _ _)
      (exp_pos _).le (h.nn _ _)) (test_lower hv _ _) (exp_pos _).le
        (mul_nonneg (h.nn _ _) (h.nn _ _))
  have hl := jensen hf (tilt_int h (test_meas _ _) (test_upper hv _)) hlow
  rw [hf'] at hl
  have b := beta_pos
  have hr := hl.trans ((le_div_iff₀' b).mpr k)
  exact (le_log_iff_exp_le ((exp_pos _).trans_le hr)).mpr hr

theorem explicit_gain (hp : Odd p) (hv : 0 < v) :
    let g := 4 * exp (-3*π^2*v) * (∫ t in (p:ℝ)/2..p, gaussian v t)
    0 < g ∧ g ≤ log (ratio p / beta) := by
  have hp' := hp.pos
  have h := tail_pos (show 0 < (p:ℝ) by positivity) hv
  refine ⟨by positivity,le_trans ?_ (log_gain hp hv)⟩
  rw [decay_sq,show -3*π^2*v = -(3*π^2*v) by ring]
  convert! mul_le_mul_of_nonneg_left (overlap_lower (show 0 < (p:ℝ) by positivity) hv)
    (exp_pos (-(3*π^2*v))).le using 1
  ring

theorem strict_odd (hp : Odd p) : beta < ratio p := by
  have h := (explicit_gain hp one_pos).1.trans_le (explicit_gain hp one_pos).2
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hr : 0 < ratio p := div_pos (theta_pos p) (by have := hp.pos; positivity)
  exact (one_lt_div beta_pos).mp ((Real.log_pos_iff (div_pos hr beta_pos).le).mp h)

end Corners.Gauss
