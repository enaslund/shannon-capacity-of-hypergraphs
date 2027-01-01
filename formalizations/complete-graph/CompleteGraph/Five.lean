module

public import CompleteGraph.Four
public import CompleteGraph.Design

@[expose] public section

/-!
# The five-letter bound and further steps from a single binary input
-/

noncomputable section
namespace Shannon.Complete

/-- A one-step inequality using the design and the unit secant. -/
theorem design_unit {n : ℕ} [NeZero n] {x : ℝ} (hx : 0 < x) (h : x ≤ k n)
    (h1 : 10 ≤ x^3) :
    10*x^3 + x^6 * (F 1-1) ≤ k (n+1) ^ 6 := by
  have he := F_secant zero_le_one (by linarith : 1 ≤ x^3/10)
  refine le_trans ?_ (k_step hx h)
  linarith only [mul_le_mul_of_nonneg_left he (pow_pos hx 3).le]

theorem five_unit : 2.541474428678 < k 5 := by
  have h := design_unit (by norm_num) four_unit.le (by norm_num)
  have h' : (2.541474428678:ℝ)^6 < k 5 ^ 6 := by
    linarith only [h, solstice]
  exact lt_of_pow_lt_pow_left₀ 6 (k_pos 5).le h'

end Shannon.Complete
