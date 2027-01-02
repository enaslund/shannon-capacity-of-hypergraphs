module

public import Shannon.Debit

@[expose] public section

/-!
# A lower quadrature rule for a product

Subtract an affine minorant from each factor, and drop the product
of the two nonnegative remainders. Only first moments and areas
are needed. The error is of fourth order on smooth pieces.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory intervalIntegral

lemma deriv_blend (x y t) : HasDerivAt (fun u => blend u x y) (y-x) t := by
  simp only [blend]
  apply ((((hasDerivAt_id' t).const_sub 1).mul_const x).fun_add
    ((hasDerivAt_id' t).mul_const y)).congr_deriv
  ring

namespace mean
variable {f g : ℝ → ℝ}

lemma lin (hf : Continuous f) (a b : ℝ) :
    mean (fun t => (a+b*t)*f t) =
      a*mean f+b*mean (fun t => t*f t) := by
  simp_rw [add_mul,mul_assoc]
  rw [add (by fun_prop) (by fun_prop),mul,mul]

lemma bilinear (a b c d : ℝ) :
    mean (fun t => (a+b*t)*(c+d*t)) =
    a*c+(a*d+b*c)/2+b*d/3 := by
  have h : Deg 5 (fun t => (a+b*t)*(c+d*t)) :=
    ((Deg.affine a b).mul (Deg.affine c d)).mono (by decide)
  rw [mean,h.integrate,Deg.boole]; ring

lemma product (hf : Continuous f) (hg : Continuous g) {a b c d : ℝ}
    (ha : ∀ t ∈ Icc (0:ℝ) 1, a+b*t ≤ f t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, c+d*t ≤ g t) :
    (a*mean g+b*mean (fun t => t*g t)) + (c*mean f+d*mean (fun t => t*f t)) -
      (a*c+(a*d+b*c)/2+b*d/3) ≤ mean (fun t => f t*g t) := by
  rw [← lin hg,← lin hf,← bilinear,← add (by fun_prop) (by fun_prop),
    ← sub (by fun_prop) (by fun_prop)]
  apply mono (by fun_prop) (by fun_prop)
  intro t ht
  linarith only [mul_nonneg (sub_nonneg.mpr (ha t ht)) (sub_nonneg.mpr (hb t ht))]

end mean

namespace Spline

variable (f g : Spline) (x y a b : ℝ)

def moment :=
  if x=y then f.val x/2 else (f.integral 1 y - f.avg 1 x y)/(y-x)

lemma mean_moment :
    mean (fun t => t*f.val (blend t x y)) = f.moment x y := by
  by_cases he : x=y
  · simp only [moment,he,blend_same,ite_true]
    have hh := mean.affine 0 (f.val y)
    simpa [blend] using hh
  let F (t : ℝ) := f.integral 1 (blend t x y)
  have hd (t) : HasDerivAt F ((y-x)*f.val (blend t x y)) t := by
    apply ((f.derive 0 _).comp t (deriv_blend x y t)).congr_deriv
    rw [integral,mul_comm]
  have hu := integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := 1)
    (fun t _ => hasDerivAt_id' t) (fun t _ => hd t)
    intervalIntegrable_const ((by fun_prop : Continuous fun t => (y-x)*f.val (blend t x y)).intervalIntegrable _ _)
  rw [moment,ite_eq_right he,eq_div_iff (sub_ne_zero.mpr (Ne.symm he)),mul_comm,
    ← mean.mul,← f.mean_integral]
  simp only [F,blend_zero,blend_one,one_mul,zero_mul,sub_zero] at hu
  simpa only [mean,mul_left_comm (y-x)] using hu

def intercept (K x y : ℝ) := f.val x - (K*(x-y)^2/4+f.tolerance K)
def jump (x y : ℝ) := f.val y-f.val x

def inner (K L : ℝ) :=
  let u := f.intercept K x y
  let v := f.jump x y
  let s := g.intercept L a b
  let t := g.jump a b
  (u*g.avg 0 a b+v*g.moment a b)+(s*f.avg 0 x y+t*f.moment x y)-
    (u*s+(u*t+v*s)/2+v*t/3)

variable {f g x y a b} {K L : ℝ}

lemma Curvature.minor (h : f.Curvature K) (hi : f.Increasing) (hk : 0 ≤ K)
    (hx : -0.5 ≤ x) (hy : -0.5 ≤ y) {t} (ht : t ∈ Icc (0:ℝ) 1) :
    f.intercept K x y + f.jump x y*t ≤ f.val (blend t x y) := by
  have hl := h.bound hi hk ht hx hy
  unfold defect at hl
  rw [blend] at hl
  unfold intercept jump
  linarith only [hl,mul_le_mul_of_nonneg_left (spread_le t x y) hk]

theorem inner_le (h : f.Curvature K) (i : f.Increasing) (hk : 0 ≤ K)
    (h' : g.Curvature L) (i' : g.Increasing) (hl : 0 ≤ L)
    (hx : -0.5 ≤ x) (hy : -0.5 ≤ y) (ha : -0.5 ≤ a) (hb : -0.5 ≤ b) :
    f.inner g x y a b K L ≤
      mean (fun t => f.val (blend t x y)*g.val (blend t a b)) := by
  unfold inner
  rw [← f.mean_val,← g.mean_val,← f.mean_moment,← g.mean_moment]
  exact mean.product (by fun_prop) (by fun_prop) (fun _ ht => h.minor i hk hx hy ht)
    (fun _ ht => h'.minor i' hl ha hb ht)

end Spline
end
end Shannon
