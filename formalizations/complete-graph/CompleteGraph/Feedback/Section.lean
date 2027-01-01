module

public import CompleteGraph.Weighted

@[expose] public section

/-!
# Extrapolating a binary estimate to contacts of small first weight

Fix a single multiplicative valuation. Suppose its binary price at
(t,1) is at most g, while its price at (u,1) is at least f with u < t.
At a normalized contact (x,y) with f y > 1, necessarily x < u y.
Convexity then bounds a further linear combination of x and y by one.
-/

noncomputable section
namespace Shannon.Complete.Feedback
open Tensor Target

variable {T : Graph} (V : Global T) {u f t g x y : ℝ}

theorem extrapolate (hu : 0 < u) (ht : u < t) (hf : f ≤ F u)
    (hs : S V t 1 ≤ g) (hx : 0 ≤ x) (hy : 0 < y)
    (he : S V x y = 1) (strong : 1 < y*f) :
    (g-f)*x + (f*t-u*g)*y ≤ t-u := by
  have lo : f ≤ S V u 1 := hf.trans (F_le V _)
  have z : x < u*y := by
    by_contra! hn
    have h : y * S V u 1 ≤ 1 := by
      refine le_trans ?_ he.le
      unfold S
      rw [← ordered.scale V _ hy.le]
      apply ordered.mono V
      · intro i
        fin_cases i <;> simp [hx,hy.le]
      · intro i
        fin_cases i <;> simp
        linarith only [hn]
    exact strong.not_ge ((mul_le_mul_of_nonneg_left lo hy.le).trans h)
  have hp : 0 < t*y-x :=
    sub_pos.mpr (z.trans (mul_lt_mul_of_pos_right ht hy))
  have h : (t*y-x) * S V u 1 ≤ (t-u) * S V x y + (u*y-x) * S V t 1 := by
    unfold S
    rw [← ordered.scale V _ hp.le]
    apply ordered.mix V _ _ (sub_nonneg.mpr ht.le) (sub_nonneg.mpr z.le)
    · intro i
      fin_cases i <;> simp <;> linarith only
    · intro i
      fin_cases i <;> simp [hx,hy.le]
    · intro i
      fin_cases i <;> simp [(hu.trans ht).le]
  rw [he] at h
  linarith only [h,mul_le_mul_of_nonneg_left lo hp.le,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr z.le)]

end Shannon.Complete.Feedback
