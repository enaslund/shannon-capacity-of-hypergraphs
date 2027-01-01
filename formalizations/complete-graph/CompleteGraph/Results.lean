module

public import CompleteGraph.AlphaBounds
public import CompleteGraph.Explicit
public import CompleteGraph.Progress.Tail

@[expose] public section

/-!
# Combined bounds on the capacity and on positive-length codes

The upper inequalities hold at all positive lengths. A strict lower
bound for capacity gives a lower bound at all sufficiently large lengths.
-/

noncomputable section
namespace Shannon.Complete
open Real Filter

variable {n d : ℕ}

theorem cube_uniform_root (hn : 4 ≤ n) :
    k n < (41.9847*(n:ℝ)-0.1)^((1:ℝ)/3) := by
  have : NeZero n := ⟨by omega⟩
  have h := Real.rpow_lt_rpow (pow_nonneg (k_pos n).le 3) (cube_uniform hn)
    (by norm_num : 0 < (3:ℝ)⁻¹)
  have e := Real.pow_rpow_inv_natCast (k_pos n).le (by decide : 3 ≠ (0:ℕ))
  simp only [Nat.cast_ofNat] at e
  rw [e] at h
  rwa [one_div]

/-- A common range for the lower, cube-root and square-root estimates. -/
theorem bounds_refined (hn : 4 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+3+1.125*log ((n:ℝ)+6))^(-(log 3/log 2))) < k n ∧
    k n < (41.9847*(n:ℝ)-0.1)^((1:ℝ)/3) ∧
    k n ≤ 1+2*√((n:ℝ)-2) :=
  ⟨lower_all_log hn,cube_uniform_root hn,square_root (by omega)⟩

theorem alpha_of_cube [NeZero n] (hd : 0 < d) {b : ℝ} (h : k n ^ 3 < b) :
    (alpha n d:ℝ)^3 < b^d := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (alpha_upper hd) 3).trans_lt ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_lt_pow_left₀ h (pow_nonneg (k_pos _).le _) hd.ne'

theorem alpha_uniform (hn : 4 ≤ n) (hd : 0 < d) :
    (alpha n d:ℝ)^3 < (41.9847*(n:ℝ)-0.1)^d := by
  have : NeZero n := ⟨by omega⟩
  exact alpha_of_cube hd (cube_uniform hn)

theorem alpha_log (hn : 4 ≤ n) (hd : 0 < d) :
    (alpha n d:ℝ)^3 < (((n:ℝ)-2.4999) *
      (41.852738837631 + 1.518773872/(log ((n:ℝ)-2.4999)-0.327708)))^d := by
  have : NeZero n := ⟨by omega⟩
  exact alpha_of_cube hd (cube_log hn)

theorem alpha_refined (hn : 4 ≤ n) :
    ∀ᶠ d : ℕ in atTop,
      (√10 * exp (-9.36 * ((n:ℝ)+3+1.125*log ((n:ℝ)+6))^(-(log 3/log 2))))^d <
        (alpha n d:ℝ) ∧
      (alpha n d:ℝ)^3 < (41.9847*(n:ℝ)-0.1)^d ∧
      (alpha n d:ℝ) ≤ (1+2*√((n:ℝ)-2))^d := by
  have : NeZero n := ⟨by omega⟩
  filter_upwards [alpha_lower (by positivity) (lower_all_log hn),
    eventually_gt_atTop (0:ℕ)] with d h hd
  exact ⟨h,alpha_uniform hn hd,(alpha_bounds hn hd).2⟩

end Shannon.Complete
