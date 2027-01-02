module

public import Shannon.PlanePrice

@[expose] public section

namespace Shannon.Row.Plane
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral Shape Probe

/-- Lower bound for the cumulative integral, with 0 ≤ s ≤ 0.1276.
Only the separated lifts use s > 0. -/
def area (s t : ℝ) :=
  if t < 1.194 then R t + 0.091 * (max 0 (t-1))^2 / 2
  else 0.69674+(shape.G 1.8-shape.G (h t))/4+s*(0.094^2-bonusArea (h t)/2)

variable [regime : Policy] (V : Prices)

lemma second {t} (ht : t ∈ Icc (1.194:ℝ) 2.094) :
    (shape.G 1.8-shape.G (h t))/4 + (0.094^2-bonusArea (h t)/2)*rate V ≤
      (price V).pay 1.194 t := by
  have hd (t) : HasDerivAt h (-2) t := by
    simpa using! ((hasDerivAt_id' t).const_sub 2.094).const_mul 2
  have hp : Continuous shape.peak := by unfold peak; fun_prop
  have he : Continuous extra := by unfold extra; fun_prop
  have hu : Continuous h := by unfold h; fun_prop
  have hi := (hp.comp hu).intervalIntegrable (μ := volume) 1.194 t
  have hj := (he.comp hu).intervalIntegrable (μ := volume) 1.194 t
  have hb := (price V).bound ht.1 ((hi.div_const 2).add (hj.mul_const (rate V)))
    (fun x hx => above V ⟨hx.1,hx.2.trans_le ht.2⟩)
  rw [integral_add (hi.div_const 2) (hj.mul_const _),intervalIntegral.integral_div,
    intervalIntegral.integral_mul_const] at hb
  simp only [Function.comp_apply] at hb
  rw [primitive (by norm_num : (-2:ℝ) ≠ 0) hp shape.G_deriv hd,
    primitive (by norm_num : (-2:ℝ) ≠ 0) he bonusDeriv hd,
    show h 1.194 = 1.8 by norm_num [h],show bonusArea 1.8 = 2*0.094^2 by norm_num [bonusArea]] at hb
  linarith

/-- The common mixed price is needed only for the complete ordinary part. -/
lemma trade {s : ℝ} (hs : s ∈ Icc (0:ℝ) 0.1276) (ok : 0 < s → regime.split)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) (0.094^2)) :
    0.00274 + s*z ≤ credit V 0.194 + z*rate V := by
  have ha := ordinary V
  have h₁ := mul_nonneg hz.1 (coeff_nonneg V)
  unfold rate
  split
  · rcases le_total s (coeff V) with h|h
    · linarith [mul_le_mul_of_nonneg_right h hz.1]
    have he := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h)
    linarith [combined V,hs.2]
  rename_i k
  have h := hs.1.antisymm (not_lt.mp (mt ok k))
  rw [← h,zero_mul,mul_zero]
  simpa using ha

theorem cumulative {l t s : ℝ} (hs : s ∈ Icc (0:ℝ) 0.1276) (ok : 0 < s → regime.split)
    (hl : l ≤ 0.1) (h₁ : l ≤ t) (h₂ : t ≤ 2.094) :
    area s t - (max 0 l)^2/2 ≤ (price V).pay l t := by
  unfold area
  split
  · rename_i ht
    have h := fallback V (x := max 0 (t-1)) ⟨le_max_left _ _,max_le (by norm_num)
      (by linarith)⟩
    linarith [first V hl h₁ ht.le]
  rename_i ht
  have h := first V hl (by linarith : l ≤ 1.194) le_rfl
  rw [show R 1.194 = 0.694 by norm_num [R],show max (0:ℝ) (1.194-1) = 0.194 by norm_num] at h
  rw [← (price V).add l 1.194 t]
  have hz := trade V hs ok (z := 0.094^2-bonusArea (Plane.h t)/2)
    ⟨sub_nonneg.mpr (area_le _).2,sub_le_self _ (area_le _).1⟩
  linarith only [h,hz,second V (t := t) ⟨not_lt.mp ht,h₂⟩]

end
end Shannon.Row.Plane
