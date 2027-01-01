module

public import CompleteGraph.CheckedTable
public import CompleteGraph.General

@[expose] public section

/-!
# Using the certified table

The integer returned by `lowerDigits` gives the original lower bound
in billionths. See PreciseTable.lean for the refined calculation.
-/

namespace Shannon.Complete
open Ladder

def lowerDigits (n : ℕ) : ℕ :=
  if n = 4 then 2441271042 else (moves.getD (n-5) ⟨0,0,0,0⟩).printed

theorem table_from_four (seed : 2.441271042 < k 4) {n : ℕ} (lo : 4 ≤ n) (hi : n ≤ 512) :
    (lowerDigits n:ℝ)/10^9 < k n := by
  by_cases h : n = 4
  · subst n; norm_num [lowerDigits] at seed ⊢; exact seed
  have idx : n-5 < moves.length := by rw [Ladder.length]; omega
  rw [lowerDigits,ite_eq_right h,List.getD_eq_getElem _ _ idx]
  simpa only [show 4+1+(n-5) = n by omega] using
    sound valid (by decide : 0 < 4) (start seed.le) verified (n-5) idx

set_option maxRecDepth 10000 in
theorem at_twenty (seed : 2.441271042 < k 4) : 3.006669664 < k 20 := by
  have h := table_from_four seed (by decide : 4 ≤ 20) (by decide)
  rw [show lowerDigits 20 = 3006669664 by decide +kernel] at h
  norm_num at h ⊢
  exact h

set_option maxRecDepth 10000 in
theorem at_512 (seed : 2.441271042 < k 4) : 3.160826546 < k 512 := by
  have h := table_from_four seed (by decide : 4 ≤ 512) (by decide)
  rw [show lowerDigits 512 = 3160826546 by decide +kernel] at h
  norm_num at h ⊢
  exact h

theorem after_512 (seed : 2.441271042 < k 4) {n : ℕ} (hn : 512 ≤ n) :
    √10 * Real.exp (-(((0.000459:ℝ)^(-Growth.δ) +
      0.38027 * Growth.δ * ((n:ℝ)-512))^(-(Real.log 3/Real.log 2)))) < k n := by
  have u := Real.log_le_log (by norm_num) (at_512 seed).le
  have l := LogBounds.lower 3160826546 1000000000 1150833550000000 (by decide +kernel)
  have e : Growth.deficit 512 < 0.000459 := by
    norm_num at l u
    unfold Growth.deficit
    linarith only [l,u,LogBounds.ten.2]
  simpa only [Nat.cast_ofNat] using Growth.envelope.continue_from
    (by norm_num) (by decide) hn (by norm_num) e (by norm_num)

end Shannon.Complete
