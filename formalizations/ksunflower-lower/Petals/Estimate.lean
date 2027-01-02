module

public import Petals.Width
public import Petals.Linear
public import Mathlib.Algebra.BigOperators.Field

/-! # Explicit estimates for fair blocks of length 2⌊k/4⌋ -/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Real Finset

variable {K : ℝ} {m k : ℕ}

namespace Parameters

variable (P : Parameters K m)

lemma mean_dev : (∑ z : Word m, dev P.b z) ≤ 2^m * (3*√K/4) := by
  have hK := P.pos
  have h : (2*√K) * (∑ z : Word m, dev P.b z) ≤ ∑ z : Word m, (K + (dev P.b z)^2) := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => by linarith only [sq_nonneg (√K - dev P.b z), sq_sqrt hK.le]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*√K)
  linarith only [h, mean_square P.b0 P.b1 m, congrArg ((2:ℝ)^m * ·) (sq_sqrt hK.le),
    mul_le_mul_of_nonneg_left P.short (by positivity : 0 ≤ (2:ℝ)^m)]

lemma mean_factor : 2^m * (P.q - 132/√K) ≤ ∑ z, P.factor z := by
  apply le_trans _ (sum_le_sum fun z _ => le_max_right _ _)
  have hK := P.pos
  have e : 132/√K = 132*√K/K := by field_simp; nlinarith [sq_sqrt hK.le]
  simp only [M, sum_sub_distrib, ← sum_div, ← mul_sum, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [e, mul_sub, ← mul_div_assoc]
  apply sub_le_sub_left
  rw [div_le_div_iff_of_pos_right hK]
  linarith only [P.mean_dev,mul_nonneg (by positivity : (0:ℝ) ≤ 2^m) (sqrt_nonneg K)]

end Parameters

/-- For this block length the uncorrected slope is between 3/4 and 4/5. -/
private lemma make_parameters (hK : 4 ≤ K) (h₁ : 6*K/25 ≤ m) (h₂ : (m:ℝ) ≤ K/4) :
    ∃ P : Parameters K (2*m), P.b = 1 - 1/(2*K) := by
  have hk : 0 < K := by linarith
  let d := 1/(2*K)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)
  have hb := sub_nonneg.mpr hd'
  have hm : 3/25 ≤ m*d ∧ (m:ℝ)*d ≤ 1/8 := by
    unfold d
    rw [← mul_div_assoc, le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith
  refine ⟨⟨1-d, hK, by push_cast; linarith, hb, sub_le_self 1 hd, ?_, ?_, ?_⟩, rfl⟩
  · unfold d; field_simp; ring
  · rw [sub_eq_add_neg]
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -d) (2*m)
    push_cast at h
    linarith only [hm.2,h]
  · have ht := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith : -2 ≤ d) m) (pow_nonneg hb m)
    rw [← mul_pow] at ht
    have e : ((1-d)*(1+d))^m ≤ 1 :=
      pow_le_one₀ (mul_nonneg hb (by positivity)) (by nlinarith [sq_nonneg d])
    have h : (1-d)^m ≤ 25/28 := by
      linarith only [ht,e,mul_le_mul_of_nonneg_left hm.1 (pow_nonneg hb m)]
    rw [pow_mul']
    exact (pow_le_pow_left₀ (pow_nonneg hb m) h 2).trans (by norm_num)

private lemma power_gap {r b : ℝ} (hr : 0 ≤ r) (h : r ≤ b) (hu : r ≤ 1) (m : ℕ) :
    (m:ℝ)*(b-r)*r^m ≤ b^m - r^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have h₁ := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hr m)) hu
    linarith only [h₁,mul_le_mul_of_nonneg_right ih hr,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h m) (sub_nonneg.mpr h)]

private lemma take_root (hK : 10^6 ≤ K) (h₁ : 6*K/25 ≤ m) (h₂ : (m:ℝ) ≤ K/4) :
    (2 - 1/K - 1000/K^(3/2:ℝ))^(2*m) ≤ 2^(2*m) * ((1 - 1/(2*K))^(2*m) - 132/√K) := by
  have hk : 0 < K := by linarith
  have hs : 1000 ≤ √K := (le_sqrt (by norm_num) hk.le).mpr (by linarith)
  let b := 1 - 1/(2*K)
  let r := b - 500/(K*√K)
  have e : 2 - 1/K - 1000/K^(3/2:ℝ) = 2*r := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hk, rpow_one, ← sqrt_eq_rpow]
    unfold r b
    field_simp
    ring
  have hr : 1 - 1/K ≤ r := by
    unfold r b
    field_simp
    linarith
  have hr₀ : 0 ≤ r := (sub_nonneg.mpr ((div_le_one hk).mpr (by linarith))).trans hr
  have hrb : r ≤ b := sub_le_self _ (by positivity)
  have hr₁ : r ≤ 1 := hrb.trans (sub_le_self _ (by positivity))
  have hp : 3/4 ≤ r^m := by
    have h : (m:ℝ) * (1/K) ≤ 1/4 := by
      rw [← mul_div_assoc, div_le_iff₀ hk]; linarith
    have h' := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) m
    rw [add_sub_cancel] at h'
    linarith only [h,h',mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg m)]
  have hp' : 9/16 ≤ r^(2*m) := by
    rw [pow_mul']
    exact le_trans (by norm_num : (9:ℝ)/16 ≤ (3/4)^2) (pow_le_pow_left₀ (by norm_num) hp 2)
  have hgap := power_gap hr₀ hrb hr₁ (2*m)
  have hl : 12*K/25 ≤ ((2*m:ℕ):ℝ) := by push_cast; linarith
  have h₃ : 132/√K ≤ ((2*m:ℕ):ℝ)*(b-r)*r^(2*m) := by
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hrb)) hp'
      (by norm_num) (mul_nonneg (Nat.cast_nonneg (2*m)) (sub_nonneg.mpr hrb)))
    rw [show b-r = 500/(K*√K) by unfold r; ring]
    field_simp
    norm_num
  rw [e,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change r^(2*m) ≤ b^(2*m) - _
  linarith only [hgap,h₃]

private lemma large_lower (hk : 10^6 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ fracSF k 1 1 := by
  let m := k / 4
  have hm : 0 < 2*m := by unfold m; omega
  have hK : 10^6 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 6*(k:ℝ)/25 ≤ m := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 6*k ≤ m*25 by unfold m; omega)
  have h₂ : (m:ℝ) ≤ (k:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show m*4 ≤ k by unfold m; omega)
  obtain ⟨P,hb⟩ := make_parameters (by linarith) (by linarith) h₂
  apply le_of_pow_le_pow_left₀ hm.ne' (zero_le_one.trans (one_le_frac k))
  exact (take_root hK h₁ h₂).trans (by rw [← hb]; exact P.mean_factor.trans (P.factor_bound hm))

/-- For k below the crossover the geometric rank is stronger. -/
theorem fractional_lower (hk : 1 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ fracSF k 1 1 := by
  rcases le_total (10^6) k with hl|hl
  · exact large_lower hl
  apply le_trans _ (geometric_lower hk)
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hs : √k ≤ 1000 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num at hl ⊢; exact_mod_cast hl⟩
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hK, rpow_one, ← sqrt_eq_rpow]
  have h : 1/(k:ℝ) ≤ 1000/(k*√k) := by field_simp; exact hs
  linarith only [h,show 2/(k:ℝ) = 2*(1/k) by ring]

end Shannon.Petals.Block
