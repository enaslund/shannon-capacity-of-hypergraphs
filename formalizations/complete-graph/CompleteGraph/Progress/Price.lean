module

public import CompleteGraph.Progress.Segment

@[expose] public section

/-!
# Bounding the price on a chord

A supporting line of the logarithm at each midpoint turns the product
estimate into two linear inequalities, one at either end of the chord.
-/

noncomputable section
namespace Shannon.Complete.Growth.Curve
open Real LogBounds

def P : ℝ := 1.58496251

theorem p_upper : p ≤ P := by
  rw [p,div_le_iff₀ (log_pos (by norm_num)),P]
  linarith only [two.1,three.2]

theorem log_target : 2.23644528 ≤ log 9.36 := by
  have h := lower 936 100 2236445280000000 (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem target {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t)
    (h : log x + P * log t < 2.23644528) : x * t^p < 9.36 := by
  have ht₀ := zero_lt_one.trans_le ht
  rw [← log_lt_log_iff (by positivity) (by norm_num),
    log_mul hx.ne' (rpow_pos_of_pos ht₀ _).ne',log_rpow ht₀]
  refine lt_of_le_of_lt ?_ (h.trans_le log_target)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right p_upper (log_nonneg ht))

def budget (A B L H x y : ℝ) : Prop :=
  2*x/A + P*(H+2*y/B) < L + 4.82140779

theorem budget_lerp {a b u v L H A B t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (l : budget A B L H a u) (r : budget A B L H b v) :
    budget A B L H (lerp a b t) (lerp u v t) := by
  unfold budget at *
  rw [show 2*lerp a b t/A + P*(H+2*lerp u v t/B) =
      (1-t)*(2*a/A+P*(H+2*u/B)) + t*(2*b/A+P*(H+2*v/B)) by unfold lerp; ring]
  rcases hu.eq_or_lt with rfl|he
  · simpa using r
  linarith only [mul_lt_mul_of_pos_left l (sub_pos.mpr he),mul_le_mul_of_nonneg_left r.le ht]

theorem chord {a b u v L H : ℝ} (ha : 0 < a) (hab : a ≤ b) (hv : 1 ≤ v) (hu : v ≤ u)
    (hl : L ≤ log (2/(a+b))) (hh : log ((u+v)/2) ≤ H)
    (l : budget (a+b) (u+v) L H a u) (r : budget (a+b) (u+v) L H b v)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    lerp a b t * (lerp u v t)^p < 9.36 := by
  have hx := ha.trans_le (lerp_mem hab ht ht').1
  have hv₀ := zero_lt_one.trans_le hv
  have hy : 1 ≤ lerp u v t := by
    refine le_trans ?_ (lerp_le (hv.trans hu) hv ht ht')
    unfold lerp; linarith
  have hy₀ := zero_lt_one.trans_le hy
  have hu₀ := hv₀.trans_le hu
  have hb := ha.trans_le hab
  have lx := log_le_sub_one_of_pos (mul_pos (by positivity : 0 < 2/(a+b)) hx)
  rw [log_mul (by positivity) hx.ne',div_mul_eq_mul_div] at lx
  have ly := log_le_sub_one_of_pos (div_pos hy₀ (by positivity : 0 < (u+v)/2))
  rw [log_div hy₀.ne' (by positivity),div_div_eq_mul_div,mul_comm (lerp u v t)] at ly
  have e := budget_lerp ht ht' l r
  apply target hx hy
  unfold budget P at e
  unfold P
  linarith only [e,lx,ly,hl,hh]

end Shannon.Complete.Growth.Curve
