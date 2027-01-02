module

public import Shannon.Run

@[expose] public section

/-!
# Pooled scores

For a letter of value v use max(0, h*(1-(1-v)/(w*e))). The endpoint
distribution has a point mass at zero and a constant density on (0,h).
The middle distribution adds a second copy of the top part of this
interval. The same formula acts on every successive antiderivative.
-/

namespace Shannon.Probe.Pooled
noncomputable section
open MeasureTheory Set Alphabet Jet intervalIntegral

structure Rule where
  e : ℝ
  h : ℝ
  w : ℝ
  he : 0 < e
  hh : 0 < h
  hw : 1 ≤ w
  fits : (1+w)*e ≤ 1

namespace Rule
variable (R : Rule)

def r := R.w*R.e
def l := R.h*(1-1/R.w)
def c (i : Bool) := 1 - R.r - if i then R.e else 0

lemma wp : 0 < R.w := by linarith [R.hw]
lemma rp : 0 < R.r := mul_pos R.wp R.he
lemma le_r : R.e ≤ R.r := le_mul_of_one_le_left R.he.le R.hw
lemma cap : R.e ≤ 1-R.r := by unfold r; linarith [R.fits]

def score : Reading where
  f v := max 0 (R.h*(1-(1-v)/R.r))
  cont := by fun_prop
  mid a b c h := by
    refine max_le (by positivity) ?_
    apply le_trans _ (div_le_div_of_nonneg_right
      (add_le_add (le_max_right _ _) (le_max_right _ _)) (by norm_num))
    apply le_of_eq
    linear_combination -(R.h / (2*R.r))*h

lemma lower {t} (ht : t ≤ 1-R.r) : R.score.f t = 0 := by
  apply max_eq_left
  exact mul_nonpos_of_nonneg_of_nonpos R.hh.le (sub_nonpos.mpr
    ((one_le_div R.rp).mpr (by linarith)))

lemma upper {t} (ht : 1-R.r ≤ t) :
    R.score.f t = R.h*(1-(1-t)/R.r) := by
  apply max_eq_right
  exact mul_nonneg R.hh.le (sub_nonneg.mpr ((div_le_one R.rp).mpr (by linarith)))

def window (b : Bool) (F : Jet ℝ) : Jet ℝ := fun n x =>
  R.c b * F n x + R.r / R.h * (F (n+1) x - F (n+1) (x-R.h) +
    if b then F (n+1) (x-R.l) - F (n+1) (x-R.h) else 0)

lemma valid {F : Jet ℝ} (hF : Valid F) (b) : Valid (R.window b F) := by
  have a (y : ℝ) : Valid fun n x => F (n+1) (x-y) := by
    rw [show (fun n x => F (n+1) (x-y)) = shift (prim F) 1 (-y) by
      ext; simp [shift,prim,sub_eq_add_neg]]
    exact hF.integral.moved one_ne_zero (-y)
  have h : Valid fun n x => (if b then F (n+1) (x-R.l) - F (n+1) (x-R.h) else 0) := by
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      rw [show (fun (_ : ℕ) (_ : ℝ) => (0:ℝ)) = flat 0 by ext; simp [flat]]
      exact Valid.constant 0
    exact (a R.l).sub (a R.h)
  exact (hF.mul (R.c b)).add (((hF.integral.sub (a R.h)).add h).mul (R.r/R.h))

lemma right {F : Jet ℝ} (hF : Valid F) (x t : ℝ) (ht : 1-R.r ≤ t) (ht' : t ≤ 1) :
    (∫ y in t..1, F 0 (x-R.score.f y)) =
      R.r/R.h * (F 1 (x-R.h*(1-(1-t)/R.r)) - F 1 (x-R.h)) := by
  have hp := R.rp
  have hh := R.hh
  rw [integral_congr_Ioo_of_le (g := fun y => F 0
      (-R.h/R.r*y+(x-R.h+R.h/R.r))) ht' ?_,
    integral_comp_mul_add (F 0) (by exact div_ne_zero (neg_ne_zero.mpr hh.ne') hp.ne'),
    smul_eq_mul,(hF 0).2,
    show -R.h/R.r*1+(x-R.h+R.h/R.r) = x-R.h by ring,
    show -R.h/R.r*t+(x-R.h+R.h/R.r) = x-R.h*(1-(1-t)/R.r) by ring]
  · rw [inv_div]; ring
  intro y hy
  dsimp only
  rw [R.upper (ht.trans hy.1.le)]
  congr 1
  ring

lemma tail {F : Jet ℝ} (hF : Valid F) (x t : ℝ) (ht : 1-R.r ≤ t) (ht' : t ≤ 1) :
    IntervalIntegrable (fun y => F 0 (x-R.score.f y)) volume t 1 := by
  have hi := ((hF 0).1 (-R.h/R.r*(t)+(x-R.h+R.h/R.r))
    (-R.h/R.r*1+(x-R.h+R.h/R.r))).comp_add_right (x-R.h+R.h/R.r)
  rw [add_sub_cancel_right,add_sub_cancel_right] at hi
  have hb : -R.h/R.r ≠ 0 := div_ne_zero (neg_ne_zero.mpr R.hh.ne') R.rp.ne'
  have hk := hi.comp_mul_left (c := -R.h/R.r)
  rw [mul_div_cancel_left₀ _ hb,mul_div_cancel_left₀ _ hb] at hk
  apply hk.congr
  intro y hy
  rw [uIoc_of_le ht'] at hy
  dsimp only
  rw [R.upper (ht.trans hy.1.le)]
  congr 1
  ring

lemma full {F : Jet ℝ} (hF : Valid F) (x a : ℝ) (ha : a ≤ 1-R.r) :
    IntervalIntegrable (fun y => F 0 (x-R.score.f y)) volume a 1 ∧
    (∫ y in a..1, F 0 (x-R.score.f y)) =
      (1-R.r-a)*F 0 x + R.r/R.h*(F 1 x-F 1 (x-R.h)) := by
  let f (y : ℝ) := F 0 (x-R.score.f y)
  have hi : IntervalIntegrable f volume a (1-R.r) := by
    apply (intervalIntegrable_const (c := F 0 x)).congr
    intro y hy
    rw [uIoc_of_le ha] at hy
    simp only [f,R.lower hy.2,sub_zero]
  have hr := R.tail hF x (1-R.r) le_rfl (by linarith [R.rp])
  refine ⟨hi.trans hr,?_⟩
  rw [← integral_add_adjacent_intervals hi hr,
    R.right hF x (1-R.r) le_rfl (by linarith [R.rp]),sub_sub_cancel,div_self R.rp.ne',
    sub_self,mul_zero,sub_zero,integral_congr_Ioo_of_le (g := fun _ => F 0 x) ha ?_,
    intervalIntegral.integral_const,smul_eq_mul]
  intro t ht
  simp [f,R.lower ht.2.le]

end Rule
end
end Shannon.Probe.Pooled
