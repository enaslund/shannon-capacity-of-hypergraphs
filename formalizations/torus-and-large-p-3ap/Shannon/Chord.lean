module

public import Shannon.Folds

@[expose] public section

/-! # Interpolating primitives -/

namespace Shannon
noncomputable section
open Set MeasureTheory

variable {v : ℝ}

lemma blend_mem {x y a b : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : blend v x y ∈ Icc a b :=
  ⟨by simpa using blend_le hv hx.1 hy.1,by simpa using blend_le hv hx.2 hy.2⟩

lemma blend_dist {x y : ℝ} (v) : blend v x y - x = v*(y-x) := by unfold blend; ring

lemma blend_add (v x y a b) :
    blend v (x+a) (y+b) = blend v x y + blend v a b := by unfold blend; ring

lemma blend_sub (v x y a b) :
    blend v (x-a) (y-b) = blend v x y - blend v a b := by unfold blend; ring

lemma blend_mul (v a x y) : blend v (a*x) (a*y) = a*blend v x y := by unfold blend; ring

lemma defect_mul (v a b x y) :
    blend v (a*x) (b*y) - blend v a b * blend v x y = v*(1-v)*(b-a)*(y-x) := by
  unfold blend; ring

lemma defect_nonneg {f g : ℝ → ℝ} {a b : ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (h : MonotoneOn g (Icc a b)) (hv : v ∈ Icc (0:ℝ) 1) {x y}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : 0 ≤ defect v x y f := by
  have hf : Differentiable ℝ f := fun t => (d t).differentiableAt
  have hh : MonotoneOn (deriv f) (interior (Icc a b)) := by
    rw [show deriv f = g from funext fun t => (d t).deriv]
    exact h.mono interior_subset
  have H := hh.convexOn_of_deriv (convex_Icc a b) hf.continuous.continuousOn hf.differentiableOn
  exact sub_nonneg.mpr (H.2 hx hy (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel _ _))

lemma defect_bound {f g : ℝ → ℝ} {a b M : ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → g y - g x ≤ M*(y-x))
    (hv : v ∈ Icc (0:ℝ) 1) {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    defect v x y f ≤ M/2*spread v x y := by
  let F (t : ℝ) := M/2*t^2 - f t
  have hd (t) : HasDerivAt F (M*t - g t) t := by
    apply (((hasDerivAt_id' t).fun_pow 2 |>.const_mul (M/2)).sub (d t)).congr_deriv
    norm_num; ring
  have hh : MonotoneOn (fun t => M*t - g t) (Icc a b) := by
    intro x hx y hy hxy
    linarith only [h x hx y hy hxy]
  have H := defect_nonneg hd hh hv hx hy
  unfold defect F at H
  rw [blend_sub,blend_mul,blend_square] at H
  unfold defect; linarith only [H]

lemma defect_lower {f g : ℝ → ℝ} {a b m : ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → m*(y-x) ≤ g y-g x)
    (hv : v ∈ Icc (0:ℝ) 1) {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    m/2*spread v x y ≤ defect v x y f := by
  have H := defect_bound (fun t => (d t).neg) (M := -m)
    (fun x hx y hy he => by linarith only [h x hx y hy he]) hv hx hy
  unfold defect blend at *
  simp only [Pi.neg_apply] at H
  linarith only [H]

namespace Spline
variable {f : Spline} {x y M : ℝ}

lemma area_convex (h : f.Increasing) (hv : v ∈ Icc (0:ℝ) 1) (x y) :
    0 ≤ defect v x y (f.integral 1) :=
  defect_nonneg (g := f.val) (f.derive 0) (h.mono.monotoneOn _)
    hv ⟨min_le_left x y,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

lemma area_error (h : f.Steepness M) (hm : 0 ≤ M) (hv : v ∈ Icc (0:ℝ) 1) (x y) :
    defect v x y (f.integral 1) ≤ M/2*spread v x y :=
  defect_bound (g := f.val) (f.derive 0) (fun _ _ _ _ he => h.le hm he)
    hv ⟨min_le_left x y,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

end Spline
end
end Shannon
