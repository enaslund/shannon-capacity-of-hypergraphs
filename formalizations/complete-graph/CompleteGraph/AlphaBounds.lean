module

public import CompleteGraph.JointLimit
public import CompleteGraph.Intervals
public import CompleteGraph.Curve

@[expose] public section

/-!
# Applying the estimates to the extremal function

The upper estimates apply at every positive length. For any finite
range of alphabets, a single length threshold suffices for all rows
of the table at once.
-/

noncomputable section
namespace Shannon.Complete
open Filter

variable {n d : ℕ}

theorem alpha_upper [NeZero n] (hd : 0 < d) : (alpha n d:ℝ) ≤ k n ^ d := by
  obtain ⟨ι,f,w,hw,e⟩ := alpha_attained n d
  rw [e]
  exact hw.card_le_capacity_pow diag hd

theorem alpha_bounds (hn : 4 ≤ n) (hd : 0 < d) :
    (alpha n d:ℝ) ^ 3 ≤ (42.106768139*((n:ℝ)-2.4691662611))^d ∧
    (alpha n d:ℝ) ≤ (1+2*√((n:ℝ)-2))^d := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (alpha_upper hd) 3).trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (k_pos n).le _) (cube_refined hn) d
  · exact (alpha_upper hd).trans (pow_le_pow_left₀ (k_pos n).le (bounds hn).2.2 d)

theorem alpha_upper_table (hn : 4 ≤ n) (hd : 0 < d) :
    (alpha n d:ℝ) < ((upperDigits n:ℝ)/10^15)^d := by
  have : NeZero n := ⟨by omega⟩
  exact (alpha_upper hd).trans_lt (pow_lt_pow_left₀ (upper_table hn) (k_pos n).le hd.ne')

theorem alpha_lower [NeZero n] {b : ℝ} (hb : 0 ≤ b) (h : b < k n) :
    ∀ᶠ d : ℕ in atTop, b^d < (alpha n d:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),(alpha_limit n).eventually_const_lt h] with d hd e
  have u := pow_lt_pow_left₀ e hb hd.ne'
  rwa [alphaRate,Real.rpow_inv_natCast_pow (by positivity) hd.ne'] at u

theorem alpha_intervals :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 4 ≤ n → n ≤ 512 →
      ((lowerDigits n:ℝ)/10^9)^d < (alpha n d:ℝ) ∧
      (alpha n d:ℝ) < ((upperDigits n:ℝ)/10^15)^d := by
  have h : ∀ᶠ d : ℕ in atTop, ∀ n ∈ Set.Icc 4 512,
      ((lowerDigits n:ℝ)/10^9)^d < (alpha n d:ℝ) := by
    apply (eventually_all_finite (Set.finite_Icc (4:ℕ) 512)).mpr
    rintro n ⟨lo,hi⟩
    have : NeZero n := ⟨by omega⟩
    exact alpha_lower (by positivity) (lower_table lo hi)
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with d H hd
  exact fun n lo hi => ⟨H n ⟨lo,hi⟩,alpha_upper_table lo hd⟩

theorem alpha_above_three :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 20 ≤ n → 3^d < alpha n d := by
  filter_upwards [alpha_lower (by norm_num) (above_three (by decide : 20 ≤ 20))] with d h
  intro n hn
  exact lt_of_lt_of_le (by exact_mod_cast h : 3^d < alpha 20 d) (alpha_mono hn d)

end Shannon.Complete
