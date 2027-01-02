module

public import Shannon.Behrend
public import Shannon.Potential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Shannon
noncomputable section
open Real Filter Topology

lemma loss_nonneg (N : ℕ) : 0 ≤ loss N := by
  unfold loss
  by_cases hr : rothNumberNat N = 0
  · simp [hr]
  exact div_nonneg (logb_nonneg (by norm_num)
    ((one_le_div (by positivity : 0 < (rothNumberNat N:ℝ))).mpr
      (Nat.cast_le.mpr (rothNumberNat_le N)))) (sqrt_nonneg _)

lemma log_bound {a C : ℝ} {N n : ℕ} (ha : 0 < a) (hC : 0 < C)
    (hN : 0 < N) (hn : 0 < n)
    (h : (N:ℝ) * (C * a^n) ≤ (1+16*n*((N:ℝ)^((n:ℝ)⁻¹))^2) * rothNumberNat N) :
    logb 2 ((N:ℝ)/rothNumberNat N) ≤ n * logb 2 a⁻¹ + 2*logb 2 N/n +
      logb 2 n + (logb 2 17 - logb 2 C) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  let x := (N:ℝ)^((n:ℝ)⁻¹)
  have hx : 1 ≤ x := one_le_rpow hN' (by positivity)
  have hx' := one_le_pow₀ hx (n := 2)
  have h₁ : 1+16*(n:ℝ)*x^2 ≤ 17*n*x^2 := by nlinarith [one_le_mul_of_one_le_of_one_le hn' hx']
  have h₂ := h.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  have hr : 0 < (rothNumberNat N:ℝ) := by
    apply pos_of_mul_pos_right ((show 0 < (N:ℝ)*(C*a^n) by positivity).trans_le h₂)
    positivity
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h₂
  have xp : 0 < x := zero_lt_one.trans_le hx
  rw [logb_mul (by positivity) (by positivity),logb_mul hC.ne' (by positivity),
    logb_mul (by positivity) hr.ne',logb_mul (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_pow,logb_pow] at hl
  unfold x at hl
  rw [logb_rpow_eq_mul_logb_of_pos (by positivity)] at hl
  rw [logb_div (by positivity) hr.ne', logb_inv,div_eq_mul_inv]
  push_cast at hl
  linarith

lemma balance {s L : ℝ} (hs : 1 ≤ s) (hL : 0 < L) :
    ∃ n : ℕ, 0 < n ∧
      n * L + 2*s^2/n + logb 2 n ≤ √(8*L) * s + logb 2 s + (L + logb 2 (2/√(2*L)+1)) := by
  let t := √(2*L)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 = 2*L := sq_sqrt (by positivity)
  have hs' := zero_lt_one.trans_le hs
  let n := ⌊2*s/t⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hp : 0 < (n:ℝ) := by positivity
  have hlow : 2*s ≤ n*t := (div_le_iff₀ ht).mp (by
    unfold n
    push_cast
    exact (Nat.lt_floor_add_one _).le)
  have hu : (n:ℝ) ≤ 2*s/t + 1 := by
    unfold n
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have h₁ : n*L ≤ s*t+L := by
    apply le_trans (mul_le_mul_of_nonneg_right hu hL.le)
    rw [show L = t^2/2 by linarith]
    field_simp
    exact le_of_eq (by ring)
  have h₂ : 2*s^2/n ≤ s*t := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hlow hs'.le]
  have h₃ : (n:ℝ) ≤ (2/t+1)*s := by
    apply hu.trans
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    linarith
  have h₄ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp h₃
  rw [logb_mul (by positivity) hs'.ne'] at h₄
  have he : √(8*L) = 2*t := by
    rw [show 8*L = (2*t)^2 by nlinarith, sqrt_sq (by positivity)]
  refine ⟨n,hn,?_⟩
  rw [he]
  change _ ≤ 2*t*s + logb 2 s + (L + logb 2 (2/t+1))
  linarith

lemma loss_majorant {a : ℝ} (ha : 0 < a) (h : a < cT) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 (√(8*logb 2 a⁻¹))) ∧
      ∀ᶠ N in atTop, loss N ≤ u N := by
  obtain ⟨C,hC,hh⟩ := behrend_power ha h
  let L := logb 2 a⁻¹
  have hL : 0 < L :=
    logb_pos (by norm_num) (one_lt_inv₀ ha |>.mpr (h.trans_le cT_le_one))
  let D := L + logb 2 (2/√(2*L)+1) + (logb 2 17 - logb 2 C)
  let s (N : ℕ) := √(logb 2 N)
  have hsTop : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp
    ((tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun N => √(8*L) + logb 2 (s N)/s N + D/s N) atTop (𝓝 (√(8*L))) := by
    simpa using ((tendsto_const_nhds (x := √(8*L))).add
      ((isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp hsTop)).add
      ((tendsto_const_nhds (x := D)).div_atTop hsTop)
  refine ⟨_,ht,?_⟩
  filter_upwards [hsTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0] with N hs hN
  obtain ⟨n,hn,he⟩ := balance hs hL
  have ht' := log_bound ha hC hN hn (hh N n hN hn)
  have hp : 0 < s N := zero_lt_one.trans_le hs
  have he' : s N ^ 2 = logb 2 N :=
    sq_sqrt (logb_nonneg (by norm_num) (by exact_mod_cast hN))
  rw [he'] at he
  apply (div_le_iff₀ hp).mpr
  simp only [add_mul,div_mul_cancel₀ _ hp.ne']
  unfold D L at *
  linarith

theorem loss_at {a : ℝ} (ha : 0 < a) (h : a < cT) :
    limsup loss atTop ≤ √(8*logb 2 a⁻¹) := by
  obtain ⟨_,ht,hu⟩ := loss_majorant ha h
  have hb : IsBoundedUnder (· ≥ ·) atTop loss :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall loss_nonneg)
  exact (limsup_le_limsup hu hb.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq ht.limsup_eq

theorem behrend_limit :
    limsup loss atTop ≤ √(8*logb 2 (1/cT)) := by
  rw [one_div]
  have ht : ContinuousAt (fun a : ℝ => √(8*logb 2 a⁻¹)) cT :=
    (continuousAt_const.mul ((continuousAt_logb (by exact inv_ne_zero cT_pos.ne')).comp
      (continuousAt_id.inv₀ cT_pos.ne'))).sqrt
  apply ge_of_tendsto (ht.continuousWithinAt (s := Set.Iio cT)).tendsto
  filter_upwards [Ioo_mem_nhdsLT cT_pos] with a ha
  exact loss_at ha.1 ha.2

/-- Ten terms of the exponential series suffice for the numerical
exponents in the integer bounds. -/
lemma coefficient_lt {a C : ℝ} (ha : 0 < a) (hc : 0 < C)
    (h : a⁻¹ < ∑ j ∈ Finset.range 10, (0.6931471803*C^2/8)^j / Nat.factorial j) :
    √(8*logb 2 a⁻¹) < C := by
  have hex : a⁻¹ < exp (0.6931471803*C^2/8) :=
    h.trans_le (sum_le_exp_of_nonneg (by positivity) _)
  have hl := (log_lt_iff_lt_exp (inv_pos.mpr ha)).mpr hex
  rw [sqrt_lt' hc,mul_comm,logb,div_mul_eq_mul_div,div_lt_iff₀ (log_pos (by norm_num))]
  linarith only [hl,mul_lt_mul_of_pos_left log_two_gt_d9 (pow_pos hc 2)]

theorem integer_sets {a C : ℝ} (ha : 0 < a) (h : a < cT)
    (hc : √(8*logb 2 a⁻¹) < C) :
    limsup loss atTop < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ S ⊆ Finset.range N, ThreeAPFree (S : Set ℕ) ∧
        (N:ℝ) < S.card * (2:ℝ) ^ (C * √(logb 2 N)) := by
  refine ⟨(loss_at ha h).trans_lt hc,?_⟩
  obtain ⟨u,ht,hu⟩ := loss_majorant ha h
  filter_upwards [eventually_gt_atTop 1,hu,ht.eventually (gt_mem_nhds hc)] with N hN hu hC
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (rothNumberNat N:ℝ) := by
    have hh : 1 ≤ rothNumberNat N :=
      ThreeAPFree.le_rothNumberNat {0} (by simp) (by simp; omega) rfl
    exact_mod_cast hh
  have ht' := (div_lt_iff₀ (sqrt_pos.mpr (logb_pos (by norm_num : (1:ℝ) < 2) hN'))).mp
    (show loss N < C from hu.trans_lt hC)
  obtain ⟨S,hs,hs',hS⟩ := rothNumberNat_spec N
  refine ⟨S,hs,hS,?_⟩
  rw [hs',mul_comm,← div_lt_iff₀ hp]
  exact (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2)
    (div_pos (by linarith) hp)).mp ht'

end
end Shannon
