module

public import CompleteGraph.Precision
public import CompleteGraph.Explicit.Candidates
public import CompleteGraph.Clifford
public import CompleteGraph.FiniteColumns
public import CompleteGraph.Records
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Numerical intervals

These are the original nine-place lower estimates and the strict upper
estimates for every n ≥ 4. PreciseTable.lean improves the lower endpoints.
-/

namespace Shannon.Complete

/-- Strict upper endpoints in units of 10⁻¹⁵. -/
def upperDigits (n : ℕ) : ℕ :=
  if n < 26 then [
    3494075659390222, 4155876207173069, 4755081724803428,
    5302393540636391, 5806769841224131, 6275475648965431,
    6607452135084000, 6901144519169000, 7173195086806000,
    7419695310537000, 7648269150939000, 7864810371021000,
    8070232088962000, 8269322245022000, 8459204826362000,
    8640206184333000, 8812886447705000, 8978168987368000,
    9137316385945000, 9295074894648000, 9450699334390000,
    9596984529698000].getD (n-4) 0
  else Trial.Table.Explicit.bestDigits n (cubeDigits n)

theorem upper_table {n : ℕ} (lo : 4 ≤ n) : k n < (upperDigits n:ℝ)/10^15 := by
  by_cases hi : n < 26
  case neg =>
    rw [upperDigits, ite_eq_right hi]
    exact Trial.Table.Explicit.best_lt lo (cube_rounded lo)
  interval_cases n
  · exact upper_four.trans_eq (by norm_num [upperDigits])
  · exact upper_five.trans_eq (by norm_num [upperDigits])
  · exact upper_six.trans_eq (by norm_num [upperDigits])
  · exact upper_seven.trans_eq (by norm_num [upperDigits])
  · exact upper_eight.trans_eq (by norm_num [upperDigits])
  · exact upper_nine.trans_eq (by norm_num [upperDigits])
  · exact upper_10.trans_eq (by norm_num [upperDigits])
  · exact upper_11.trans_eq (by norm_num [upperDigits])
  · exact upper_12.trans_eq (by norm_num [upperDigits])
  · exact upper_13.trans_eq (by norm_num [upperDigits])
  · exact upper_14.trans_eq (by norm_num [upperDigits])
  · exact upper_15.trans_eq (by norm_num [upperDigits])
  · exact upper_16.trans_eq (by norm_num [upperDigits])
  · exact upper_17.trans_eq (by norm_num [upperDigits])
  · exact upper_18.trans_eq (by norm_num [upperDigits])
  · exact upper_19.trans_eq (by norm_num [upperDigits])
  · exact upper_20.trans_eq (by norm_num [upperDigits])
  · exact upper_21.trans_eq (by norm_num [upperDigits])
  · exact upper_22.trans_eq (by norm_num [upperDigits])
  · exact upper_23.trans_eq (by norm_num [upperDigits])
  · exact upper_24.trans_eq (by norm_num [upperDigits])
  · exact upper_25.trans_eq (by norm_num [upperDigits])

/-- Simultaneous strict lower and upper bounds for the range 4 through 512. -/
theorem interval_table {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 512) :
    (lowerDigits n:ℝ)/10^9 < k n ∧ k n < (upperDigits n:ℝ)/10^15 :=
  ⟨lower_table lo hi, upper_table lo⟩

theorem four_interval : 2.441271042 < k 4 ∧ k 4 < 3.494075659390222 := ⟨four, upper_four⟩

theorem five_interval : 2.547825615 < k 5 ∧ k 5 < 4.155876207173069 := ⟨five, upper_five⟩

end Shannon.Complete
