module

public import CompleteGraph.Table
public import CompleteGraph.Feedback

@[expose] public section

/-! # Explicit lower bounds from four letters onward -/

namespace Shannon.Complete

/-- Integer floors, in billionths, for the original 509 bounds. -/
theorem lower_table {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 512) :
    (lowerDigits n:ℝ)/10^9 < k n := table_from_four four lo hi

theorem twenty : 3.006669664 < k 20 := at_twenty four

theorem above_three {n : ℕ} (hn : 20 ≤ n) : 3 < k n :=
  (show 3 < (3.006669664:ℝ) by norm_num).trans (twenty.trans_le (k_mono (by decide) hn))

theorem five_twelve : 3.160826546 < k 512 := at_512 four

theorem lower_tail {n : ℕ} (hn : 512 ≤ n) :
    √10 * Real.exp (-(((0.000459:ℝ)^(-Growth.δ) +
      0.38027 * Growth.δ * ((n:ℝ)-512))^(-(Real.log 3/Real.log 2)))) < k n :=
  after_512 four hn

end Shannon.Complete
