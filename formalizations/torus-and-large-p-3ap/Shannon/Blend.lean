module

public import Shannon.LayerPrices

@[expose] public section

/-!
# Chord estimates

The interpolation loss is measured as a multiple of the variance of
a two-point distribution. We keep the parameter separate so that
both abscissas and ordinates can be interpolated with the same weights.
-/

namespace Shannon
noncomputable section
open Set

def blend (v a b : ℝ) := (1-v)*a+v*b
def spread (v x y : ℝ) := v*(1-v)*(x-y)^2
def defect (v x y : ℝ) (f : ℝ → ℝ) := blend v (f x) (f y)-f (blend v x y)

variable {v x y x' y' : ℝ}

lemma blend_le (hv : v ∈ Icc (0:ℝ) 1) (hx : x ≤ x') (hy : y ≤ y') :
    blend v x y ≤ blend v x' y' := add_le_add
  (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv.2)) (mul_le_mul_of_nonneg_left hy hv.1)

@[simp] lemma blend_same (v x : ℝ) : blend v x x = x := by unfold blend; ring

lemma blend_bounds (hv : v ∈ Icc (0:ℝ) 1) (h : x ≤ y) :
    blend v x y ∈ Icc x y :=
  ⟨by simpa using blend_le hv (le_refl x) h,by simpa using blend_le hv h (le_refl y)⟩

lemma spread_pos (hv : v ∈ Icc (0:ℝ) 1) (x y) : 0 ≤ spread v x y :=
  mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr hv.2)) (sq_nonneg _)

lemma spread_le (v x y) : spread v x y ≤ (x-y)^2/4 := by
  unfold spread
  linarith only [mul_nonneg (sq_nonneg (v-1/2)) (sq_nonneg (x-y))]

lemma blend_square (v x y) : blend v (x^2) (y^2) = (blend v x y)^2 + spread v x y := by
  unfold blend spread; ring

def hinge (a t : ℝ) := max 0 (t-a)
def square (a t : ℝ) := (hinge a t)^2

lemma hinge_defect (hv : v ∈ Icc (0:ℝ) 1) (x y a) : 0 ≤ defect v x y (hinge a) := by
  rw [defect,sub_nonneg]
  apply max_le
  · simpa [hinge] using blend_le hv (le_max_left 0 (x-a)) (le_max_left 0 (y-a))
  rw [show blend v x y-a = blend v (x-a) (y-a) by unfold blend; ring]
  exact blend_le hv (le_max_right _ _) (le_max_right _ _)

lemma square_defect (hv : v ∈ Icc (0:ℝ) 1) (x y a) : 0 ≤ defect v x y (square a) := by
  rw [defect,sub_nonneg,square,square,square,blend_square]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (le_max_left _ _)
    (sub_nonneg.mp (hinge_defect hv x y a)) _) (spread_pos hv _ _)

lemma square_flip (a t) : square a t + square (-a) (-t) = (t-a)^2 := by
  unfold square hinge
  rcases le_total a t with h|h
  · rw [max_eq_left (show -t - -a ≤ 0 by linarith),max_eq_right (by linarith)]; ring
  rw [max_eq_left (show t-a ≤ 0 by linarith),max_eq_right (by linarith)]; ring

lemma square_loss (hv : v ∈ Icc (0:ℝ) 1) (x y a) : defect v x y (square a) ≤ spread v x y := by
  have h := square_defect hv (-x) (-y) (-a)
  unfold defect blend at h ⊢
  rw [show (1-v)*-x+v*-y = -((1-v)*x+v*y) by ring] at h
  simp only [show ∀ t, square (-a) (-t) = (t-a)^2 - square a t from fun t => by
    linarith [square_flip a t]] at h
  unfold spread
  linarith only [h]

end
end Shannon
