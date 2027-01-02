module

public import Corners.Definitions
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The symmetric product in the upper and lower bounds -/

@[expose] public section
noncomputable section
namespace Corners
open MeasureTheory Real Set
open scoped ENNReal

def mix (x y z : ℝ) := (x*y*z)^(2/3:ℝ)

lemma mix_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ mix x y z := by unfold mix; positivity

lemma mix_mul {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    mix (x*a) (y*b) (z*c) = mix x y z * mix a b c := by
  unfold mix
  rw [show x*a*(y*b)*(z*c) = (x*y*z)*(a*b*c) by ring, Real.mul_rpow (by positivity)
    (by positivity)]

theorem mix_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * mix x y z ≤ x*y + x*z + y*z := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (p₁ := x*y) (p₂ := x*z) (p₃ := y*z)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    show x*y*(x*z)*(y*z) = (x*y*z)^2 by ring,
    ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat, ← div_eq_mul_one_div] at h
  unfold mix
  linarith

lemma mix_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mix x y z ^ 3 = (x*y*z)^2 := by
  rw [mix,← rpow_mul_natCast (by positivity),
    show (2/3:ℝ)*(↑(3:ℕ)) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]

lemma mix_self {x : ℝ} (hx : 0 ≤ x) : mix x x x = x^2 := by
  apply (pow_left_inj₀ (mix_nonneg hx hx hx) (sq_nonneg _) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [mix_cube hx hx hx]
  ring

end Corners
