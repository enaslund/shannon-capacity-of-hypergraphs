module

public import CompleteGraph.Results

/-!
# Asymptotic consequences of the finite bounds

The explicit lower estimate tends to √10. This is a limit of a sequence
of lower bounds. The limit of the capacities themselves is c₃.
-/

public section
noncomputable section
namespace Shannon.Complete
open Filter Real Asymptotics

/-- The envelope in `bounds_refined` approaches the ten-triple benchmark. -/
theorem lower_envelope_tendsto :
    Tendsto (fun n : ℕ => √10 * exp (-9.36 * ((n : ℝ) + 3 + 1.125 * log ((n : ℝ) + 6)) ^
      (-(log 3 / log 2)))) atTop (nhds (√10)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 3 + 1.125 * log ((n : ℝ) + 6)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    have h := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 6)
    linarith
  have hp := div_pos (log_pos (by norm_num : (1 : ℝ) < 3)) (log_pos (by norm_num : (1 : ℝ) < 2))
  simpa using ((((tendsto_rpow_neg_atTop hp).comp h).const_mul (-9.36)).rexp.const_mul (√10))

/-- A cube-root upper bound in asymptotic notation. -/
theorem k_isBigO : k =O[atTop] (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply IsBigO.of_bound ((41.9847 : ℝ) ^ ((1 : ℝ) / 3))
  filter_upwards [eventually_ge_atTop 4] with n hn
  have : NeZero n := ⟨by omega⟩
  rw [Real.norm_of_nonneg (k_pos n).le, Real.norm_of_nonneg (by positivity),
    ← mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have h := cube_uniform hn
  exact (cube_uniform_root hn).le.trans
    (rpow_le_rpow ((pow_nonneg (k_pos n).le 3).trans h.le)
      (sub_le_self _ (by norm_num)) (by norm_num))

end Shannon.Complete
