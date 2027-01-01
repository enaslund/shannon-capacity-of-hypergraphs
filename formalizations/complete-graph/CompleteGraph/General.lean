module

public import CompleteGraph.OrderedRate

@[expose] public section

/-!
# Lower bounds for every positive alphabet

The positive part of the deficit from √10 is controlled at the
exponent log 3 / log 2. The shifted bound is valid from four letters.
-/

noncomputable section
namespace Shannon.Complete
open Growth Real

theorem lower_general {n : ℕ} (hn : 0 < n) :
    √10 * exp (-9.6065 * (n:ℝ)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (lower_ordered hn).trans_le (o_le_k n)

theorem lower_shifted {n : ℕ} (hn : 4 ≤ n) :
    √10 * exp (-9.6065 * ((n:ℝ)+5)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  exact shifted envelope hn

/-- The rate with the originally reported coefficient. -/
theorem lower_9618 {n : ℕ} (hn : 0 < n) :
    √10 * exp (-9.618 * (n:ℝ)^(-(log 3/log 2))) < k n :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by norm_num)
      (rpow_nonneg (Nat.cast_nonneg n) _))) (sqrt_nonneg _)) (lower_general hn)

/-- Any strict numerical seed in range can restart the bound. -/
theorem lower_continue {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {b : ℝ}
    (hb : 0 < b) (h : b < k m) (d : ℝ) (hd : d = log (√10/b))
    (hd₀ : 0 < d) (hd₁ : d ≤ 0.315) :
    √10 * exp (-((d^(-δ) + 0.38027*δ*((n:ℝ)-m))^(-(log 3/log 2)))) < k n := by
  refine envelope.continue_from (by norm_num) hm hn hd₀ ?_ hd₁
  rw [hd,log_div (by positivity) hb.ne',log_sqrt (by norm_num),deficit]
  exact sub_lt_sub_left (log_lt_log hb h) _

end Shannon.Complete
