module

public import Shannon.Binary

@[expose] public section

/-!
# Scalar steps in the return through binary flags

The probability calculation below starts with the transition probabilities
for a single surviving word. The point estimate uses only the one-step
bound and domination of the finite point fractions. Neither lemma assumes
that the sequence of point fractions converges.
-/

noncomputable section

namespace Shannon.Flags

open Filter Topology

/-- With lower kernel dimension b + 3, allow arbitrarily many rows
that vanish on both spaces, then increase both ranks. -/
def transition (b : ℕ) : ℝ :=
  ∑' k : ℕ, ((1/2 : ℝ)^(b+4))^k * (1 - (1/2 : ℝ)^(b+3))

private theorem gap (n : ℕ) (hn : 0 < n) : 0 < 1 - (1/2 : ℝ)^n :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hn.ne')

theorem transition_ratio (b : ℕ) :
    transition b = (1 - (1/2 : ℝ)^(b+3)) / (1 - (1/2 : ℝ)^(b+4)) := by
  rw [transition, tsum_mul_right, tsum_geometric_of_lt_one (by positivity)
    (sub_pos.mp (gap _ (by omega))), mul_comm]
  exact (div_eq_mul_inv _ _).symm

/-- The telescoping product for initial rank r + 2. -/
theorem survival_exact (r : ℕ) :
    (∏ b ∈ Finset.range r, transition b) = (7/8) / (1 - (1/2 : ℝ)^(r+3)) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, transition_ratio, div_mul_div_cancel₀ (gap _ (by omega)).ne']

theorem survival (r : ℕ) : 7/8 ≤ ∏ b ∈ Finset.range r, transition b := by
  rw [survival_exact, le_div_iff₀ (gap _ (by omega))]
  exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

/-- Each finite fraction is below the same ceiling. Iterating the lower
estimate forces the fixed point below that ceiling as well. -/
theorem affine_limit {f : ℕ → ℝ} {a p u : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (step : ∀ n, a + (1-p)*f n ≤ f (n+1)) (upper : ∀ n, f n ≤ u) :
    a / p ≤ u := by
  have p₀ := hp.1
  have small := sub_pos.mpr hp.2
  have bound : ∀ n : ℕ, a / p + (1-p)^n * (f 0 - a / p) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h := mul_le_mul_of_nonneg_left ih small.le
      linarith only [h, step n, mul_div_cancel₀ a p₀.ne']
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one small.le
    (show 1-p < 1 by linarith)
  have ht := (hlim.mul_const (f 0 - a / p)).const_add (a / p)
  rw [zero_mul, add_zero] at ht
  exact le_of_tendsto ht (Eventually.of_forall (fun n => (bound n).trans (upper n)))

/-- The secant at 0 and 1 yields the admissible fraction s(1) - 1. -/
theorem point_secant {f : ℕ → ℝ} {s u : ℝ}
    (step : ∀ n, (f n + s)/2 ≤ f (n+1)) (upper : ∀ n, f n ≤ u) : s ≤ u := by
  have h := affine_limit (a := s/2) (p := 1/2) (by constructor <;> norm_num)
    (fun n => by linarith only [step n]) upper
  linarith

/-- The profile at any interior frequency gives the admissible logarithmic
point fraction (h(p) - 1) / p. This is the input used by the return rows. -/
theorem point_profile {T : Tensor.Graph} (V : Tensor.Global T) {h x : ℝ → ℝ}
    (M : MinProfile (Binary.s V) h x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f : ℕ → ℝ} {u : ℝ} (pos : ∀ n, 0 < f n)
    (step : ∀ n, Binary.S V 1 (f n) ≤ 2 * f (n+1)) (upper : ∀ n, f n ≤ u) :
    (h p - 1) / p ≤ rightBound u := by
  have l := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  apply affine_limit (f := fun n => rightBound (f n)) hp
  · intro n
    have h₁ := Binary.profile_lower V M hp zero_lt_one (pos n)
    have e := (Binary.bounds V).pos (div_pos zero_lt_one (pos n)).le
    have sp : 0 < Binary.S V 1 (f n) := by
      rw [Binary.homogeneity V zero_le_one (pos n), Binary.section_one]
      exact mul_pos (pos n) e
    have h₂ := div_le_div_of_nonneg_right (Real.log_le_log sp (step n)) l.le
    simp only [rightBound, Real.log_one, zero_div, mul_zero, add_zero] at h₁ ⊢
    rw [Real.log_mul (by norm_num) (pos _).ne', add_div, div_self l.ne'] at h₂
    linarith
  · intro n
    exact div_le_div_of_nonneg_right (Real.log_le_log (pos n) (upper n)) l.le

/-- Elimination of the coefficient of log g in the outer product. -/
theorem feedback {c α G : ℝ} (hα : α < 1) (h : c + α*G - 9 ≤ G) :
    (c - 9) / (1 - α) ≤ G := by
  rw [div_le_iff₀ (sub_pos.mpr hα)]
  linarith

end Shannon.Flags
