module

public import Shannon.Behrend
public import Shannon.Potential
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace Shannon
noncomputable section
open Real Filter Topology

/-- The logarithmic loss in the integer progression problem. -/
def loss (N : ℕ) := logb 2 ((N:ℝ)/rothNumberNat N) / √(logb 2 N)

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


theorem loss_at {a : ℝ} (ha : 0 < a) (h : a < cT) :
    limsup loss atTop ≤ √(8*logb 2 a⁻¹) := by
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
  have hb : IsBoundedUnder (· ≥ ·) atTop loss :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall loss_nonneg)
  refine (limsup_le_limsup ?_ hb.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq ht.limsup_eq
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

theorem behrend_limit :
    limsup loss atTop ≤ √(8*logb 2 (1/cT)) := by
  rw [one_div]
  have ht : ContinuousAt (fun a : ℝ => √(8*logb 2 a⁻¹)) cT :=
    (continuousAt_const.mul ((continuousAt_logb (by exact inv_ne_zero cT_pos.ne')).comp
      (continuousAt_id.inv₀ cT_pos.ne'))).sqrt
  apply ge_of_tendsto (ht.continuousWithinAt (s := Set.Iio cT)).tendsto
  filter_upwards [Ioo_mem_nhdsLT cT_pos] with a ha
  exact loss_at ha.1 ha.2

end
end Shannon
