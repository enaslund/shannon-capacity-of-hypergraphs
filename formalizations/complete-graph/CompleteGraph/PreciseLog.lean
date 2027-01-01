module

public import CompleteGraph.Arms.Exponential

/-!
# Directed logarithms for the numerical endpoints

For the few scalar inequalities where the error of the general logarithm
table matters, use the existing 24-term exponential bounds in reverse.
The comparison is by integer arithmetic at scale 10¹⁷.
-/

public section
namespace Shannon.Complete.PreciseLog
open Real Arms.Numeric

theorem lower (a b x : ℕ)
    (h : 0 < b ∧ x ≤ 4 * scale ∧ hi x * b ≤ a * den) :
    (x : ℝ) / 10^17 ≤ log ((a : ℝ) / b) := by
  have e : exp (asReal x) ≤ (a : ℝ) / b := by
    refine (exp_bounds x h.2.1).2.trans ?_
    rw [div_le_div_iff₀ den_pos (by exact_mod_cast h.1 : (0 : ℝ) < b)]
    exact_mod_cast h.2.2
  simpa only [asReal, scale, log_exp, Nat.cast_pow, Nat.cast_ofNat] using log_le_log (exp_pos _) e

theorem upper (a b x : ℕ)
    (h : 0 < a ∧ 0 < b ∧ x ≤ 4 * scale ∧ a * den ≤ lo x * b) :
    log ((a : ℝ) / b) ≤ (x : ℝ) / 10^17 := by
  obtain ⟨ha, hb, hx, e⟩ := h
  have u : (a : ℝ) / b ≤ exp (asReal x) := by
    refine le_trans ?_ (exp_bounds x hx).1
    rw [div_le_div_iff₀ (by positivity) den_pos]
    exact_mod_cast e
  simpa only [asReal, scale, log_exp, Nat.cast_pow, Nat.cast_ofNat] using log_le_log (by positivity) u

theorem ten : 2.30258509299404565 ≤ log 10 := by
  have h := lower 10 1 230258509299404565 (by decide +kernel)
  norm_num at h ⊢
  exact h

end Shannon.Complete.PreciseLog
