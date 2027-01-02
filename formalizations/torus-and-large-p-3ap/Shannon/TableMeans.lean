module

public import Shannon.CreditMean

@[expose] public section

/-! # Looking up mean values and mean areas -/

namespace Shannon
open Set MeasureTheory

namespace Spline
variable (f : Spline) {x : ℝ}

lemma left_one (hx : x ≤ -0.5) :
    f.integral 1 x = (x+1/2)*f.v 0 := by
  change (∫ t in (-0.5)..x, f.integral 0 t) = _
  have hh : (∫ t in (-0.5)..x, f.integral 0 t) =
      ∫ _t in (-0.5)..x, f.v 0 :=
    intervalIntegral.integral_congr (by rw [uIcc_of_ge hx]; intro y hy; exact f.left hy.2)
  rw [hh,intervalIntegral.integral_const,smul_eq_mul]; ring

lemma left_two (hx : x ≤ -0.5) :
    f.integral 2 x = (x+1/2)^2*f.v 0/2 := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => (u+1/2)^2*f.v 0/2) ((t+1/2)*f.v 0) t := by
    apply ((((hasDerivAt_id' t).add_const (1/2)).fun_pow 2).mul_const (f.v 0) |>.div_const 2).congr_deriv
    norm_num; ring
  have h : (∫ t in (-0.5)..x, f.integral 1 t) =
      ∫ t in (-0.5)..x, (t+1/2)*f.v 0 :=
    intervalIntegral.integral_congr (by rw [uIcc_of_ge hx]; intro y hy; exact f.left_one hy.2)
  change (∫ t in (-0.5)..x, f.integral 1 t) = _
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun u : ℝ => (u+1/2)*f.v 0).intervalIntegrable _ _)]
  ring

end Spline

namespace Table
variable (T : Table) (x y : Exact)

def firstAt := if Exact.le (-1/2) x then T.atArea x else (x+1/2)*Exact.billionths (T.w 0)

def secondAt := if Exact.le (-1/2) x then T.atSecond x else (x+1/2)^2*Exact.billionths (T.w 0)/2

def average :=
  if Exact.le x y && Exact.le y x then T.atValue x else (T.firstAt y-T.firstAt x)/(y-x)

def meanArea :=
  if Exact.le x y && Exact.le y x then T.firstAt x else (T.secondAt y-T.secondAt x)/(y-x)

variable {T} (h : T.Valid)
include h

lemma Valid.firstAt : (T.firstAt x).real = T.spline.integral 1 x.real := by
  unfold Table.firstAt
  split
  · rename_i he
    exact h.atArea x (by norm_num at he ⊢; exact he)
  rename_i he
  have hl : x.real ≤ -0.5 := by norm_num at he ⊢; linarith
  rw [T.spline.left_one hl]
  simp [show T.spline.v 0 = num (T.w 0) by rfl]

lemma Valid.secondAt : (T.secondAt x).real = T.spline.integral 2 x.real := by
  unfold Table.secondAt
  split
  · rename_i he
    exact h.atSecond x (by norm_num at he ⊢; exact he)
  rename_i he
  have hl : x.real ≤ -0.5 := by norm_num at he ⊢; linarith
  rw [T.spline.left_two hl]
  simp [show T.spline.v 0 = num (T.w 0) by rfl]

lemma Valid.average : (T.average x y).real = T.spline.avg 0 x.real y.real := by
  simp only [Table.average,Bool.and_eq_true,Exact.le_iff,← le_antisymm_iff,Spline.avg]
  split
  · exact h.atValue _
  simp only [Exact.real_div,Exact.real_sub,h.firstAt]

lemma Valid.meanArea : (T.meanArea x y).real = T.spline.avg 1 x.real y.real := by
  simp only [Table.meanArea,Bool.and_eq_true,Exact.le_iff,← le_antisymm_iff,Spline.avg]
  split
  · exact h.firstAt _
  simp only [Exact.real_div,Exact.real_sub,h.secondAt]

end Table
end Shannon
