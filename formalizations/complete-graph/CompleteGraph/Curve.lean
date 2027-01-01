module

public import CompleteGraph.Progress.Ordered
public import CompleteGraph.Precision
public import CompleteGraph.Inversion

@[expose] public section

/-!
# Improved all-alphabet bounds

The 72 pieces on [0.047, 0.141] give a coefficient of 9.36. The
initial estimates at eight and ten letters give the shifts for
complete and ordered alphabets respectively.
-/

noncomputable section
namespace Shannon.Complete
open Real Growth

namespace Growth.Curve

theorem after_eight {n : ℕ} (hn : 8 ≤ n) :
    deficit n < 9.36 * ((n:ℝ)+6.1)^(-p) := by
  obtain ⟨v,start,H⟩ := period
  exact rate (by norm_num) H deficit deficit_anti decrease (by decide) hn eight
    (by norm_num) (by push_cast; linarith)

theorem after_seven {n : ℕ} (hn : 7 ≤ n) :
    deficit n < 9.36 * ((n:ℝ)+6)^(-p) := by
  rcases hn.eq_or_lt with rfl|h
  · exact seven
  · exact lower_shift (by positivity) (by linarith) (after_eight h)

theorem after_four {n : ℕ} (hn : 4 ≤ n) :
    deficit n < 9.36 * ((n:ℝ)+5.6)^(-p) := by
  rcases lt_or_ge n 7 with lo|hi
  · exact short hn lo
  · exact lower_shift (by positivity) (by linarith) (after_seven hi)

end Growth.Curve

theorem lower_curve_ordered {n : ℕ} (hn : 0 < n) :
    √10 * exp (-9.36 * ((n:ℝ)+2)^(-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [neg_mul,ordered_lower_iff]
  exact Curve.ordered_all hn

theorem lower_ordered_two {n : ℕ} (hn : 2 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+3)^(-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,ordered_lower_iff]
  exact Curve.ordered_from_two hn

theorem lower_ordered_nine {n : ℕ} (hn : 9 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+4)^(-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,ordered_lower_iff]
  exact Curve.ordered_late hn

theorem lower_curve {n : ℕ} (hn : 0 < n) :
    √10 * exp (-9.36 * ((n:ℝ)+2)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (lower_curve_ordered hn).trans_le (o_le_k n)

theorem lower_from_four {n : ℕ} (hn : 4 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+5.6)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  exact Curve.after_four hn

theorem lower_from_seven {n : ℕ} (hn : 7 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+6)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  exact Curve.after_seven hn

theorem lower_from_eight {n : ℕ} (hn : 8 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+6.1)^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  exact Curve.after_eight hn

/-- Keeping the extra progress in the discrete recursion improves the
shift by an unbounded logarithmic term. -/
theorem lower_log {n : ℕ} (hn : 8 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+6.1+1.125*log (((n:ℝ)+7.225)/15.225))^
      (-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  obtain ⟨v,start,H⟩ := Curve.period
  have e := Curve.rate_log (by norm_num) H deficit deficit_anti decrease
    (by decide : 0 < 8) hn Curve.eight (by norm_num : (0:ℝ) ≤ 6.1)
    (by push_cast; linarith)
  rw [show (n:ℝ)+6.1+1.125 = n+7.225 by ring] at e
  norm_num at e ⊢
  exact e

theorem lower_log_ordered {n : ℕ} (hn : 10 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+4.1+1.125*log (((n:ℝ)+5.225)/15.225))^
      (-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,ordered_lower_iff]
  obtain ⟨v,start,H⟩ := Curve.period
  have e := Curve.rate_log (by norm_num) H orderedDeficit ordered_anti ordered_decrease
    (by decide : 0 < 10) hn Curve.ordered_ten (by norm_num : (0:ℝ) ≤ 4.1)
    (by push_cast; linarith)
  rw [show (n:ℝ)+4.1+1.125 = n+5.225 by ring] at e
  norm_num at e ⊢
  exact e

/-- A single logarithmically improved bound from four letters onward. -/
theorem lower_all_log {n : ℕ} (hn : 4 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+3+1.125*log ((n:ℝ)+6))^(-(log 3/log 2))) < k n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,lower_iff]
  have pos : 0 < (n:ℝ)+3+1.125*log ((n:ℝ)+6) := by
    have := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith : 1 ≤ (n:ℝ)+6)
    positivity
  rcases lt_or_ge n 8 with lo|hi
  · rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl|rfl|rfl|rfl
    · have e := LogBounds.ten.2
      refine Curve.lower_shift pos ?_ (Curve.after_four (by decide))
      norm_num
      linarith only [e]
    · have e := LogBounds.upper 11 1 2398000000000000 (by decide +kernel)
      have w := Curve.finite_seed 5 2170 hn (by decide) (by decide +kernel)
      refine Curve.lower_shift pos ?_ (w.trans_lt (Curve.finite_cost 2170 107 (by decide +kernel)))
      norm_num at e ⊢
      linarith only [e]
    · have e := LogBounds.upper 12 1 2485000000000000 (by decide +kernel)
      have w := Curve.finite_seed 6 1850 hn (by decide) (by decide +kernel)
      refine Curve.lower_shift pos ?_ (w.trans_lt (Curve.finite_cost 1850 118 (by decide +kernel)))
      norm_num at e ⊢
      linarith only [e]
    · have e := LogBounds.upper 13 1 2565000000000000 (by decide +kernel)
      refine Curve.lower_shift pos ?_ Curve.seven
      norm_num at e ⊢
      linarith only [e]
  have e := LogBounds.upper 609 40 2730000000000000 (by decide +kernel)
  have t := lower_log hi
  rw [neg_mul,lower_iff] at t
  refine Curve.lower_shift pos ?_ t
  rw [log_div (by positivity) (by norm_num)]
  have a := log_le_log (by positivity : (0:ℝ) < n+6)
    (show (n:ℝ)+6 ≤ n+7.225 by linarith)
  norm_num at e ⊢
  linarith only [a,e]

theorem bounds {n : ℕ} (hn : 4 ≤ n) :
    √10 * exp (-9.36 * ((n:ℝ)+5.6)^(-(log 3/log 2))) < k n ∧
    k n ^ 3 ≤ 42.106768139*((n:ℝ)-2.4691662611) ∧
    k n ≤ 1+2*√((n:ℝ)-2) :=
  ⟨lower_from_four hn,cube_refined hn,square_root (by omega)⟩

end Shannon.Complete
