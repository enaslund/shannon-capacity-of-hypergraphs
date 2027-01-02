module

public import Shannon.Book

@[expose] public section

/-! # Interpolation of simultaneous payments -/

namespace Shannon
noncomputable section
open Set

lemma mean.chord {f g h : ℝ → ℝ} {a : ℝ} (v : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (he : ∀ t ∈ Icc (0:ℝ) 1, blend v (f t) (g t) ≤ h t+a) :
    blend v (mean f) (mean g) ≤ mean h+a := by
  have ht := mono (g := fun t => h t+a) (blend_cont continuous_const hf hg) (hh.add continuous_const) he
  simpa only [mix _ hf hg,add hh continuous_const,constant] using ht

lemma mean.chord' {f g h : ℝ → ℝ} {a : ℝ} (v : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (he : ∀ t ∈ Icc (0:ℝ) 1, h t ≤ blend v (f t) (g t)+a) :
    mean h ≤ blend v (mean f) (mean g)+a := by
  have hl := blend_cont (continuous_const (y := v)) hf hg
  have ht := mono (g := fun t => blend v (f t) (g t)+a) hh (hl.add continuous_const) he
  simpa only [add hl continuous_const,mix _ hf hg,constant] using ht

lemma bilinear_chord {v x y a b X A e f : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (ha : A ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hp : blend v x y ≤ X+e) (hq : blend v a b ≤ A+f) :
    blend v (x*a) (y*b) ≤ X*A + (e+f+v*(1-v)*(y-x)*(b-a)) := by
  have ht := blend_mem hv hx hy
  have h₁ := mul_le_mul_of_nonneg_right hp ha.1
  have h₂ := mul_le_mul_of_nonneg_left hq ht.1
  linarith only [h₁,h₂,mul_le_of_le_one_right he ha.2,mul_le_of_le_one_left hf ht.2,
    defect_mul v x y a b]

namespace Table.Smooth
variable {T U : Table} {K L : Exact} {v x y a b : ℝ} (h : T.Smooth K)
include h

lemma unit (ht : T.spline.v T.spline.n ≤ 1) (x) : T.spline.val x ∈ Icc (0:ℝ) 1 :=
  ⟨h.toValid.nonneg x,(h.inc.bounds x).2.trans ht⟩

lemma lipschitz (x y) : |T.spline.val y-T.spline.val x| ≤ 1.3*|y-x| := by
  rcases le_total x y with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (sub_nonneg.mpr (h.inc.mono hh))]
    exact h.lip.le (by norm_num) hh
  rw [abs_sub_comm,abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr hh),
    abs_of_nonneg (sub_nonneg.mpr (h.inc.mono hh))]
  exact h.lip.le (by norm_num) hh

lemma error_pos (hv : v ∈ Icc (0:ℝ) 1) (x y) :
    0 ≤ K.real*spread v x y + T.spline.tolerance K.real :=
  add_nonneg (mul_nonneg h.pos (spread_pos hv x y))
    (div_nonneg h.pos (by positivity))

lemma product_chord (u : U.Smooth L) (ht : T.spline.v T.spline.n ≤ 1)
    (hu : U.spline.v U.spline.n ≤ 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : -0.5 ≤ x) (hy : -0.5 ≤ y) (ha : -0.5 ≤ a) (hb : -0.5 ≤ b) :
    blend v (T.spline.val x * U.spline.val a) (T.spline.val y * U.spline.val b) ≤
      T.spline.val (blend v x y) * U.spline.val (blend v a b) +
        ((K.real+0.845)*spread v x y + (L.real+0.845)*spread v a b +
          T.spline.tolerance K.real + U.spline.tolerance L.real) := by
  have h₁ := sub_le_iff_le_add.mp (h.cur.bound h.inc h.pos hv hx hy)
  have h₂ := sub_le_iff_le_add.mp (u.cur.bound u.inc u.pos hv ha hb)
  have h₃ := bilinear_chord hv (h.unit ht x) (h.unit ht y) (u.unit hu (blend v a b))
    (h.error_pos hv x y) (u.error_pos hv a b) (h₁.trans_eq (add_comm _ _))
    (h₂.trans_eq (add_comm _ _))
  have h₄ : (T.spline.val y-T.spline.val x)*(U.spline.val b-U.spline.val a)
      ≤ 0.845*((x-y)^2+(a-b)^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (h.lipschitz x y) (u.lipschitz a b) (abs_nonneg _) (by positivity)).trans ?_
    have he := sq_nonneg (|y-x|-|b-a|)
    rw [sub_sq,sq_abs,sq_abs] at he
    linarith only [he]
  unfold spread at *
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ (mul_nonneg hv.1 (sub_nonneg.mpr hv.2))]

end Table.Smooth
end
end Shannon
