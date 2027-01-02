module

public import Shannon.Trade
public import Shannon.Primitives

@[expose] public section

/-!
# Accumulated prices in the test plane

Use the width of the ordinary interval as the horizontal variable.
The change from ordinary to high occurs at width 1.194.
-/

namespace Shannon.Row.Plane
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral Shape Probe
open scoped Classical

def shape : Shape :=
  ⟨0.891,1.094,0.1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def q (t : ℝ) := (t-2/3)/1.094
def h (t : ℝ) := 2*(2.094-t)

@[fun_prop] lemma q_cont : Continuous q := by unfold q; fun_prop

lemma width_q (t : ℝ) : shape.width (q t) = t := by unfold width q; norm_num [shape]; ring
lemma ht_q (t : ℝ) : shape.ht (q t) = h t := by unfold ht q h; norm_num [shape]; ring

lemma q_mono : StrictMono q := fun _ _ h => div_lt_div_of_pos_right (by linarith) (by norm_num)

lemma qA : q 0.1 = shape.A := rfl
lemma boundary : q 1.194 = shape.A + 1 := by norm_num [q,A,shape]
lemma last : q 2.094 = shape.top := by norm_num [q,Shape.top,shape]

def extra (z : ℝ) :=
  (max 0 (z-1.109) - 2*max 0 (z-1.297) + max 0 (z-1.485))/2

def bonusArea (z : ℝ) :=
  ((max 0 (z-1.109))^2 - 2*(max 0 (z-1.297))^2 + (max 0 (z-1.485))^2)/4

lemma bonusDeriv (z) : HasDerivAt bonusArea (extra z) z := by
  have d (v : ℝ) := (trunc_pow 1 (by decide) _).comp z ((hasDerivAt_id' z).sub_const v)
  have hd := ((d 1.109).fun_sub ((d 1.297).const_mul 2)).fun_add (d 1.485)
  convert hd.div_const 4 using 1
  · rfl
  unfold extra
  ring

lemma less (z) : 0 ≤ extra z ∧ extra z ≤ 2*0.094^2/0.188 ∧
    (0 < extra z → 1+shape.ell z/2+extra z ≤ min z shape.M) := by
  simp only [extra,ell,M,shape,le_min_iff]
  simp only [max_def]
  split_ifs <;> first | linarith | (refine ⟨by linarith,by linarith,fun ht => ⟨by linarith,by linarith⟩⟩)

lemma area_le (z) : 0 ≤ bonusArea z/2 ∧ bonusArea z/2 ≤ 0.094^2 := by
  unfold bonusArea
  simp only [max_def]
  split_ifs <;> constructor <;> nlinarith [sq_nonneg (z-1.297),sq_nonneg (z-1.109),
    sq_nonneg (z-1.485)]

variable [regime : Policy] (V : Prices)

def rate := if regime.split then coeff V else 0

def price : Stream where
  cost t := 2*V.pay full (shape.slice (q t))
  pos _ := mul_nonneg (by norm_num) (V.pay_nonneg _ _)
  int l r := by
    rw [intervalIntegrable_iff,uIoc]
    have hm : Measurable (fun t => V.pay full (shape.slice (q t))) :=
      (V.slice_meas (A := full) (Y := ℝ) (E := {x : ℝ × UnitAddCircle | x.2 ∈ shape.slice x.1}) shape.slice_open).comp q_cont.measurable
    apply Integrable.const_mul
    exact integrable_of_le_of_le hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => V.pay_nonneg _ _)
      (Filter.Eventually.of_forall fun t => (V.bounds (full.cut (shape.slice (q t)))).2.trans
        measureReal_le_one) (integrable_const 0) (integrable_const 1)

lemma below {t} (ht : t < 1.194) : 2*V.pay full (band 0 t) ≤ price V t := by
  have hs := shape.base_price V (boundary ▸ q_mono ht : q t < shape.A+1)
  rw [width_q] at hs
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

lemma above {t} (ht : t ∈ Ioo 1.194 2.094) :
    shape.peak (h t)/2 + extra (h t)*rate V ≤ price V t := by
  have ha : q t ∈ Ioo (shape.A+1) shape.top := by
    rw [← boundary,← last]
    exact ⟨q_mono ht.1,q_mono ht.2⟩
  have hb := shape.wing_price V ha
  rw [ht_q] at hb
  change _ ≤ 2*V.pay full (shape.slice (q t))
  unfold rate
  split
  · rename_i ok
    obtain ⟨he,hs,hk⟩ := less (h t)
    rcases he.eq_or_lt with he|he
    · rwa [← he,zero_mul,add_zero]
    have hx : 2*extra (h t) ≤ 1-shape.ell (h t)/2 := by
      have hh : h t < 1.8 := by unfold h; linarith [ht.1]
      unfold ell
      norm_num [shape,max_def] at hs ⊢
      split <;> linarith
    have h₁ := hk he
    rw [← ht_q] at hx h₁ ⊢
    exact shape.extended V ok ha (by rwa [ht_q]) hx h₁
  simpa using hb

lemma first {l t} (hl : l ≤ 0.1) (h₁ : l ≤ t) (h₂ : t ≤ 1.194) :
    R t + credit V (max 0 (t-1)) - (max 0 l)^2/2 ≤ (price V).pay l t := by
  have hk (x) (hx : x ∈ Ioo l t) :
      ramp x ≤ price V x := by
    apply le_trans _ (below V (hx.2.trans_le h₂))
    unfold ramp
    rcases le_total x 0 with hh | hh
    · rw [max_eq_left hh,max_eq_left (by linarith),sub_zero]
      exact mul_nonneg (by norm_num) (V.pay_nonneg _ _)
    rw [max_eq_right hh]
    rcases le_or_gt x 1 with hu|hu
    · rw [max_eq_left (by linarith),sub_zero]
      exact V.short_band hu
    rw [max_eq_right (by linarith)]
    linarith [V.band_value (q:=x) (e:=0) (by linarith),V.interval_lower (e := 0) le_rfl]
  have base (u) (hu : u ∈ Icc l t) :
      R u - (max 0 l)^2/2 ≤ (price V).pay l u := by
    have hi : IntervalIntegrable ramp volume l u :=
      (show Continuous ramp by unfold ramp; fun_prop).intervalIntegrable _ _
    have h := (price V).bound hu.1 hi (fun x hx => hk x ⟨hx.1,hx.2.trans_le hu.2⟩)
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => R_deriv x) hi,
      show R l = (max 0 l)^2/2 by unfold R; rw [max_eq_left (by linarith : l-1 ≤ 0)]; ring] at h
    exact h
  rcases le_or_gt t 1 with ht|ht
  · simpa [max_eq_left (by linarith : t-1 ≤ 0),credit] using base t ⟨h₁,le_rfl⟩
  have hi : IntervalIntegrable (fun x => 1+bonus V (x-1)) volume 1 t :=
    intervalIntegrable_const.add
      (Monotone.intervalIntegrable (fun _ _ h => bonus_mono V (sub_le_sub_right h 1)))
  have h₃ := (price V).bound ht.le hi (fun x hx => by
    simpa [bonus] using below V (hx.2.trans_le h₂))
  rw [integral_add intervalIntegrable_const
      (Monotone.intervalIntegrable (fun _ _ h => bonus_mono V (sub_le_sub_right h 1))),
    intervalIntegral.integral_const,smul_eq_mul,integral_comp_sub_right,sub_self] at h₃
  rw [← (price V).add l 1 t,max_eq_right (by linarith : 0 ≤ t-1)]
  have h₄ := base 1 ⟨by linarith,ht.le⟩
  norm_num [R] at h₄
  unfold R credit
  rw [max_eq_right (by linarith : 0 ≤ t),max_eq_right (by linarith : 0 ≤ t-1)]
  linarith

end
end Shannon.Row.Plane
