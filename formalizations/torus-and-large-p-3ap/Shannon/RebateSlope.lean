module

public import Shannon.Chord

@[expose] public section

namespace Shannon
noncomputable section
open Set MeasureTheory intervalIntegral

lemma change_bounds {f g : ℝ → ℝ} {l r a b x y : ℝ}
    (hd : ∀ z, HasDerivAt f (g z) z) (hg : Continuous g)
    (h : ∀ z ∈ Icc l r, g z ∈ Icc a b)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (he : x ≤ y) :
    f y-f x ∈ Icc (a*(y-x)) (b*(y-x)) := by
  have hs := Icc_subset_Icc hx.1 hy.2
  have hu := integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hg.intervalIntegrable (μ := volume) x y)
  have hi := integral_mono_on_of_le_Ioo he (intervalIntegrable_const (c := a))
    (hg.intervalIntegrable (μ := volume) x y) fun t ht => (h _ (hs (Ioo_subset_Icc_self ht))).1
  have hj := integral_mono_on_of_le_Ioo he (hg.intervalIntegrable (μ := volume) x y)
    (intervalIntegrable_const (c := b)) fun t ht => (h _ (hs (Ioo_subset_Icc_self ht))).2
  rw [hu,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi hj
  exact ⟨hi,hj⟩

namespace Row.Rebate

def inputs := Icc (-0.5:ℝ) (-0.05)
def widths := Icc (0.01:ℝ) 0.34

variable (R : Rebate) (x z : ℝ)

def grad := R.A x+z*(2*R.B x+z*(3*R.C x+z*(4*R.d)))
def cross := z*(R.e+z*(R.f+z*R.g))
def joint := z*(z*(R.e/2+z*(R.f/3+z*(R.g/4))))

@[fun_prop] lemma continuous_poly : Continuous (R.poly x) := by unfold poly; fun_prop
@[fun_prop] lemma continuous_grad : Continuous (R.grad x) := by unfold grad; fun_prop
@[fun_prop] lemma continuous_cross : Continuous R.cross := by unfold cross; fun_prop

lemma derive_poly : HasDerivAt (R.poly x) (R.grad x z) z := by
  have h := hasDerivAt_id' z
  have h₁ := (h.mul_const R.d).const_add (R.C x)
  have h₂ := (h.mul h₁).const_add (R.B x)
  have h₃ := (h.mul h₂).const_add (R.A x)
  exact ((h.mul h₃).const_add (-R.r)).congr_deriv (by simp only [Pi.mul_apply,grad]; ring)

lemma derive_joint : HasDerivAt R.joint (R.cross z) z := by
  have h := hasDerivAt_id' z
  have h₁ := (h.mul_const (R.g/4)).const_add (R.f/3)
  have h₂ := (h.mul h₁).const_add (R.e/2)
  exact (h.mul (h.mul h₂)).congr_deriv (by simp only [Pi.mul_apply,cross]; ring)

lemma identity : R.primitive x z = R.primitive 0 z+x*R.joint z := by
  unfold primitive A B C joint; ring

structure Regular : Prop where
  height : ∀ x ∈ inputs, ∀ z ∈ widths, R.poly x z ∈ Icc (0:ℝ) 0.18
  derivative : ∀ x ∈ inputs, ∀ z ∈ widths, R.grad x z ∈ Icc (0.05:ℝ) 1.5
  mixed : ∀ z ∈ widths, R.cross z ∈ Icc (-0.08:ℝ) 0.08

namespace Regular
variable {R} (h : R.Regular) {x y z w v : ℝ}
include h

lemma difference (hx : x ∈ inputs) (hz : z ∈ widths) (hw : w ∈ widths) (he : z ≤ w) :
    R.primitive x w - R.primitive x z ∈ Icc (0*(w-z)) (0.18*(w-z)) :=
  change_bounds (R.derive _) (R.continuous_poly x) (h.height x hx) hz hw he

lemma mix (hz : z ∈ widths) (hw : w ∈ widths) :
    |R.joint w-R.joint z| ≤ 0.08*|w-z| := by
  have hh {a b} (ha : a ∈ widths) (hb : b ∈ widths) := change_bounds R.derive_joint R.continuous_cross h.mixed ha hb
  rcases le_total z w with he|he
  · rw [abs_le,abs_of_nonneg (sub_nonneg.mpr he)]
    rw [← neg_mul]
    exact hh hz hw he
  rw [abs_sub_comm,abs_sub_comm w z,abs_le,abs_of_nonneg (sub_nonneg.mpr he),← neg_mul]
  exact hh hw hz he

lemma slope (hx : x ∈ inputs) (hz : z ∈ widths) (hw : w ∈ widths) (he : z ≤ w) :
    R.poly x w - R.poly x z ∈ Icc (0.05*(w-z)) (1.5*(w-z)) :=
  change_bounds (R.derive_poly _) (R.continuous_grad _) (h.derivative x hx) hz hw he

omit h in
lemma split (R : Rebate) (v x y z w) :
    blend v (R.primitive x z) (R.primitive y w) -
    R.primitive (blend v x y) (blend v z w) =
    defect v z w (R.primitive (blend v x y)) +
    v*(1-v)*(y-x)*(R.joint w-R.joint z) := by
  unfold defect blend
  rw [R.identity x,R.identity y,R.identity ((1-v)*x+v*y) ((1-v)*z+v*w),
    R.identity ((1-v)*x+v*y) z,R.identity ((1-v)*x+v*y) w]
  ring

lemma lower (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hz : z ∈ widths) (hw : w ∈ widths) :
    R.primitive (blend v x y) (blend v z w) ≤
    blend v (R.primitive x z) (R.primitive y w) + 0.064*spread v x y := by
  have hi := blend_mem hv hx hy
  have hl := defect_lower (R.derive _) (m := 0.05)
    (fun _ ha _ hb he => (h.slope hi ha hb he).1) hv hz hw
  have hj := h.mix hz hw
  have ht : -(0.064*(x-y)^2+0.025*(z-w)^2) ≤ (y-x)*(R.joint w-R.joint z) := by
    have hu := mul_le_mul_of_nonneg_left hj (abs_nonneg (y-x))
    rw [← abs_mul] at hu
    have hk := (neg_le_abs _).trans hu
    nlinarith only [hk,sq_nonneg (0.8*|y-x|-0.5*|w-z|),sq_abs (y-x),sq_abs (w-z)]
  have hj := mul_le_mul_of_nonneg_left ht (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))
  have he := split R v x y z w
  unfold spread at *
  linarith only [he,hj,hl]

lemma upper (hv : v ∈ Icc (0:ℝ) 1) (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hz : z ∈ widths) (hw : w ∈ widths) (hc : |w-z| ≤ 0.4*|y-x|) :
    blend v (R.primitive x z) (R.primitive y w) ≤
      R.primitive (blend v x y) (blend v z w) + 0.152*spread v x y := by
  have hi := blend_mem hv hx hy
  have hl := defect_bound (R.derive _) (M := 1.5)
    (fun _ ha _ hb he => (h.slope hi ha hb he).2) hv hz hw
  have hm := mul_le_mul_of_nonneg_left ((h.mix hz hw).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))) (abs_nonneg (y-x))
  rw [← abs_mul] at hm
  replace hm := (le_abs_self _).trans hm
  have hu : (y-x)*(R.joint w-R.joint z) ≤ 0.032*(x-y)^2 := by
    linear_combination hm + 0.032 * sq_abs (y-x)
  have hs : (z-w)^2 ≤ 0.16*(x-y)^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [mul_pow,sq_abs,sq_abs] at he
    linarith
  have hp := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  have he := split R v x y z w
  unfold spread at *
  linarith only [he,hl,mul_le_mul_of_nonneg_left hu hp,mul_le_mul_of_nonneg_left hs hp]

end Regular
end Row.Rebate
end
end Shannon
