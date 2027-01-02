module

public import Shannon.Blend

@[expose] public section

/-!
# A continuous lower envelope for the plane

Just above the change at 1.194 we use a ramp to bring in the
extra credit for a complete ordinary interval. The downward
changes of slope cost nothing in a lower chord estimate.
-/

namespace Shannon.Row.Plane
noncomputable section
open Set Shape

def curve (s t : ℝ) :=
  0.5*square 0 t - 0.4545*square 1 t - 0.006404*hinge 1.194 t -
    0.09*hinge 1.205417 t + 0.2045*square 1.194 t -
    (0.25-0.5*s)*square 1.3515 t - s*square 1.4455 t -
    (0.5-0.5*s)*square 1.5395 t - 0.5*square 1.6485 t + square 2.094 t

variable {s t x y v : ℝ}

lemma reverse (t a k : ℝ) (h : k = 2*(2.094-a)) :
    (max 0 (Plane.h t-k))^2 = 4*((t-a)^2-square a t) := by
  rw [← square_flip,add_sub_cancel_left]
  unfold Plane.h square hinge
  rcases le_total t a with h'|h'
  · rw [max_eq_right (by linarith),max_eq_right (by linarith)]; rw [h]; ring
  rw [max_eq_left (by linarith),max_eq_left (by linarith)]; ring

lemma reverse_zero (t : ℝ) : (max 0 (h t))^2 = 4*((t-2.094)^2-square 2.094 t) := by
  simpa using reverse t 2.094 0 (by norm_num)

lemma high_eq (ht : 1.194 ≤ t) :
    curve s t + (0.001027562-0.09*((t-1.194)-hinge 1.205417 t)) =
      0.69674+(shape.G 1.8-shape.G (h t))/4+s*(0.094^2-bonusArea (h t)/2) := by
  have h₀ : square 0 t = t^2 := by unfold square hinge; rw [sub_zero,max_eq_right (by linarith)]
  have h₁ : square 1 t = (t-1)^2 := by unfold square hinge; rw [max_eq_right (by linarith)]
  have h₂ : hinge 1.194 t = t-1.194 := max_eq_right (by linarith)
  rw [curve,h₀,h₁,square,h₂]
  norm_num [G,shape,bonusArea]
  rw [reverse_zero,reverse t (3297/2000) (891/1000) (by norm_num),
    reverse t (3079/2000) (1109/1000) (by norm_num),reverse t (2891/2000) (1297/1000) (by norm_num),
    reverse t (2703/2000) (297/200) (by norm_num)]
  rw [show (2.094:ℝ) = 1047/500 by norm_num]
  ring

lemma curve_le (s t) : curve s t ≤ area s (min t 2.094) := by
  rcases le_or_gt t 2.094 with hu|hu
  · rw [min_eq_left hu,area]
    split
    · rename_i ht
      have h₀ (a : ℝ) (ha : 1.194 ≤ a) : hinge a t = 0 := max_eq_left (by linarith)
      unfold curve square
      rw [h₀ _ le_rfl,h₀ 1.205417 (by norm_num),h₀ 1.3515 (by norm_num),
        h₀ 1.4455 (by norm_num),h₀ 1.5395 (by norm_num),h₀ 1.6485 (by norm_num),
        h₀ 2.094 (by norm_num)]
      simp only [R,hinge,sub_zero]
      exact le_of_eq (by ring)
    rename_i ht
    rw [← high_eq (not_lt.mp ht)]
    linarith only [show t-1.205417 ≤ hinge 1.205417 t from le_max_right _ _]
  rw [min_eq_right hu.le,area,ite_eq_right (by norm_num)]
  have he : h t ≤ 0 := by unfold h; linarith
  have ha : shape.G (h t) = shape.G 0 := by
    unfold G
    norm_num [shape]
    rw [max_eq_left he,max_eq_left (by linarith),max_eq_left (by linarith),
      max_eq_left (by linarith)]
    norm_num
  have hb : bonusArea (h t) = bonusArea 0 := by
    unfold bonusArea
    rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    norm_num
  have hc := high_eq (s := s) (t := t) (by linarith)
  rw [ha,hb] at hc
  rw [show h 2.094 = 0 by norm_num [h]]
  linarith only [hc,show t-1.205417 ≤ hinge 1.205417 t from le_max_right _ _]

set_option maxHeartbeats 600000 in
lemma curve_loss (hs : s ∈ Icc (0:ℝ) 0.1276) (hv : v ∈ Icc (0:ℝ) 1) (x y) :
    defect v x y (curve s) ≤ 1.7045*spread v x y := by
  have h₁ := mul_nonneg (show 0 ≤ 0.25-0.5*s by linarith [hs.2])
    (square_defect hv x y 1.3515)
  have h₂ := mul_nonneg hs.1 (square_defect hv x y 1.4455)
  have h₃ := mul_nonneg (show 0 ≤ 0.5-0.5*s by linarith [hs.2])
    (square_defect hv x y 1.5395)
  have h₄ := square_defect hv x y 1
  have h₅ := square_defect hv x y 1.6485
  have h₆ := hinge_defect hv x y 1.194
  have h₇ := hinge_defect hv x y 1.205417
  have h₈ := square_loss hv x y 0
  have h₉ := square_loss hv x y 1.194
  have h₁₀ := square_loss hv x y 2.094
  unfold curve
  simp only [defect,blend] at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀]

end
end Shannon.Row.Plane
