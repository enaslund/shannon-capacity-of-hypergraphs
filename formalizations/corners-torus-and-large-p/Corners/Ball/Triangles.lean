module

public import Corners.Ball.Product
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Volume of triples in a thin annulus -/

@[expose] public section
noncomputable section
namespace Corners.Ball
open MeasureTheory Set Real
open scoped ENNReal

variable {d n : ℕ} {R a : ℝ}

def rim (d : ℕ) (R a : ℝ) :=
  {x : Vec d | exp (-4*a)*R^2 ≤ rad x ^ 2 ∧ rad x ≤ R}

lemma rim_meas : MeasurableSet (rim d R a) :=
  (measurableSet_le measurable_const (rad_continuous.pow 2).measurable).inter disk_meas

def triangles (d : ℕ) (R a : ℝ) :=
  sumsIn (rim d R a) (rim d R a) (rim d R a)

lemma triangles_meas : MeasurableSet (triangles d R a) :=
  sumsIn_measurable rim_meas rim_meas rim_meas

lemma triangles_fin : volume (triangles d R a) ≠ ⊤ := by
  refine ne_of_lt ((measure_mono (show triangles d R a ⊆ disk d R ×ˢ disk d R from
    fun _ h => ⟨h.1.2,h.2.1.2⟩)).trans_lt ?_)
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_lt_top disk_fin.lt_top disk_fin.lt_top

def width (d : ℕ) : ℝ := 3/(2*d)

lemma width_pos (hd : 0 < d) : 0 < width d := by unfold width; positivity

open Riesz

lemma full (hd : 0 < d) (hr : 0 < R) : J d R R R = vol d R ^ 2 * ballRatio d := by
  have h := vol_pos hd (show (0:ℝ) < 1 by norm_num)
  rw [J_scale d hr,ratio_eq,scale_unit d hr.le]
  field_simp

lemma thin_loss (hd : 0 < d) (hr : 0 < R) :
    J d (exp (-3/d)*R) R R ≤ vol d R ^ 2 * ballRatio d / 7 := by
  have h := sharp hd (ball (R := exp (-3/d)*R)) (ball (R := R)) (ball (R := R))
  change J d _ R R ≤ ballRatio d * mix (vol d (exp (-3/d)*R)) (vol d R) (vol d R) at h
  rw [vol_scale hd hr.le (exp_pos _).le,← exp_nat_mul,
    show (d:ℝ)*(-3/d) = -3 by field_simp] at h
  have v := vol_pos hd hr
  have e : exp (-3)^2 ≤ (1/7:ℝ)^3 := by
    rw [Real.exp_neg,inv_pow,inv_eq_one_div]
    have e : (27:ℝ)/10 < exp 1 := by linarith [exp_one_gt_d9]
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10) e.le 3
    rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*1 = 3 by norm_num] at k
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hm : mix (exp (-3)*vol d R) (vol d R) (vol d R) ≤ vol d R ^ 2 / 7 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mix_cube (by positivity) v.le v.le]
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ vol d R ^ 6 by positivity)]
  exact h.trans ((mul_le_mul_of_nonneg_left hm (ratio_nn _)).trans_eq (by ring))

lemma rim_or_small (hd : 0 < d) (hr : 0 < R) {x : Vec d} (hx : x ∈ disk _ R) :
    x ∈ rim d R (width d) ∨ x ∈ disk d (exp (-3/d)*R) := by
  by_cases h : rad x ≤ exp (-3/d)*R
  · exact Or.inr h
  refine Or.inl ⟨?_,hx⟩
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ exp (-3/d)*R by positivity) (le_of_not_ge h) 2)
  rw [mul_pow,sq (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply le_of_eq
  congr 1
  unfold width
  field_simp
  ring

theorem triangles_lower (hd : 0 < d) (hr : 0 < R) :
    4/7 * (vol d R ^ 2 * ballRatio d) ≤ volume.real (triangles d R (width d)) := by
  let r := exp (-3/d)*R
  let D := disk d R
  let B := disk d r
  let T := triangles d R (width d)
  have sub : sumsIn D D D ⊆ T ∪ (sumsIn B D D ∪ (sumsIn D B D ∪ sumsIn D D B)) := by
    rintro p ⟨a,b,c⟩
    rcases rim_or_small hd hr a with i|i
    · rcases rim_or_small hd hr b with j|j
      · rcases rim_or_small hd hr c with k|k
        · exact Or.inl ⟨i,j,k⟩
        · exact Or.inr (Or.inr (Or.inr ⟨a,b,k⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a,j,c⟩))
    · exact Or.inr (Or.inl ⟨i,b,c⟩)
  have t : Region T := ⟨triangles_meas,triangles_fin⟩
  have l := (measureReal_mono sub (t.union (jt.union (jt.union jt))).fin).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  change J d R R R ≤ volume.real T + (J d r R R + (J d R r R + J d R R r)) at l
  rw [full hd hr,swap d R r R,cycle d R R r] at l
  linarith only [l,thin_loss hd hr]

end Corners.Ball
