module

public import CompleteGraph.Feedback.Data
public import CompleteGraph.Small
public import CompleteGraph.PreciseLog

@[expose] public section

/-!
# Improving the binary input to the thirteen-word comparison

One application of the tilted estimate combined with a new contact
calculation. The final step is another use of the same thirteen words.
-/

namespace Shannon.Complete
open Real

theorem feedback_input : 1.613524895292 < F 1.045763 := by
  have l := LogBounds.lower 1045763 1000000 44746762409994 (by decide +kernel)
  have u := LogBounds.upper 403381223823 250000000000 478421161856388 (by decide +kernel)
  have a := Tilt.verified 1.045763 (by norm_num) (by norm_num)
  apply LogBounds.lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l,u,a]

theorem feedback_return : 1.6495596336947 < F 1.1071233554122 := by
  apply Profiles.ReturnPoint.stronger
  apply Feedback.cut _ _ feedback_input.le <;> norm_num

/-- A second choice of the tangent point in the tilted estimate. -/
theorem feedback_input_refined : 1.613523580047137 < F 1.04576076 := by
  have l := PreciseLog.lower 104576076 100000000 4474462055331358 (by decide +kernel)
  have u := PreciseLog.upper 1613523580047137 (10^15) 47842034662505559 (by decide +kernel)
  have a := Tilt.verified 1.04576076 (by norm_num) (by norm_num)
  apply LogBounds.lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l, u, a]

/-- Moving the target and the cut together improves the binary input. -/
theorem feedback_return_refined : 1.649559634484861 < F 1.1071233555974 := by
  refine Profiles.ReturnPoint.certified ?_ (by norm_num) (by norm_num) ?_
  · apply Feedback.cut _ _ feedback_input_refined.le <;> norm_num
  · have l := PreciseLog.lower 11071233555974 (10^13) 10176507985568614 (by decide +kernel)
    have u := PreciseLog.upper 1649559634484861 (10^15) 50050836410050466 (by decide +kernel)
    norm_num at l u ⊢
    linarith only [l, u]

theorem four_refined : 2.441271042380505 < k 4 := by
  have h := four_of_binary (by norm_num) (by norm_num : (0 : ℝ) < 2.4799021511828)
    feedback_return_refined.le (by norm_num) (by norm_num)
  nlinarith only [h, k_pos 4]

theorem four : 2.441271042 < k 4 := by
  have h := four_of_binary (by norm_num) (by norm_num : (0:ℝ) < 2.4799021502539)
    feedback_return.le (by norm_num) (by norm_num)
  nlinarith only [h,k_pos 4]

/-- The supporting line for one more binary extension. -/
theorem binary_five : 2.547825615 < F 2.441271042 := by
  have l := LogBounds.lower 2441271042 1000000000 892518822340623 (by decide +kernel)
  have u := LogBounds.upper 2547825615 1000000000 935240295587421 (by decide +kernel)
  have a := Profiles.P2441.lower 2.441271042 (by norm_num)
  apply LogBounds.lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l,u,a]

theorem five : 2.547825615 < k 5 :=
  binary_five.trans_le ((F_mono (k_pos 4).le four.le).trans (F_step 4))

theorem five_refined : 2.547825616157385 < k 5 := by
  refine lt_of_lt_of_le ?_ ((F_mono (k_pos 4).le four_refined.le).trans (F_step 4))
  have l := PreciseLog.lower 2441271042380505 (10^15) 89251882268230739 (by decide +kernel)
  have u := PreciseLog.upper 2547825616157385 (10^15) 93524029586915607 (by decide +kernel)
  have a := Profiles.P2441.lower 2.441271042380505 (by norm_num)
  apply LogBounds.lower_F (by norm_num)
  norm_num at l u a ⊢
  linarith only [l, u, a]

end Shannon.Complete
