module

public import Shannon.Branched.Rounding

@[expose] public section

/-! # The joint price inequality -/

namespace Shannon.Probe.Bin
noncomputable section
open MeasureTheory intervalIntegral

variable [regime : Policy] (V : Prices)

lemma compare :
    let f := form (weight V 1) (amount false)/1000000000
    let g := form (weight V 1) (amount true)/1000000000
    f+0.6*(weight V 1 0+weight V 1 1) ≤ 2.125+0.000367 ∨ f+g ≤ 2.125+0.000503 := by
  let v := 2.125/(2+saved V)
  have hc := saved_nonneg V
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1.0625 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : v*(2+saved V) = 2.125 := div_mul_cancel₀ _ (by positivity)
  have hf : v * totalLoss false steps ≤ 1.0625*0.000345 :=
    (mul_le_mul_of_nonneg_left losses.1 hv).trans (mul_le_mul_of_nonneg_right hv' (by norm_num))
  have hg : v * totalLoss true steps ≤ 1.0625*0.000127 :=
    (mul_le_mul_of_nonneg_left losses.2 hv).trans (mul_le_mul_of_nonneg_right hv' (by norm_num))
  have hi : gross V false steps + min (3/5) (gross V true steps) ≤ 2+saved V :=
    total V fun x hx => (good x hx).1.1
  have ht := (mul_le_mul_of_nonneg_left hi hv).trans_eq he
  have hw := wt01 V zero_lt_one
  rw [mul_one] at hw
  unfold v at *
  dsimp only
  rcases le_total (3/5) (gross V true steps) with h|h
  · rw [min_eq_left h] at ht
    left
    linarith only [readout V false,hf,hw,ht]
  rw [min_eq_right h] at ht
  right
  linarith only [readout V false,readout V true,hf,hg,ht]

lemma price_credit {l u : ℝ} (h : l < u) :
    credit V u = credit V l + (u-l)*(price V l u-1) := by
  unfold credit price
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (sub_pos.mpr h).ne',
    integral_add_adjacent_intervals (bonus_mono V).intervalIntegrable
      (bonus_mono V).intervalIntegrable]

lemma budget :
    let x := saved V
    let a := rate V 2 - 1
    let b := rate V 3 - 1
    let c := rate V 4 - 1
    let d := rate V 5 - 1
    0.105825*x ≤ a ∧ 0.1325205*x ≤ b ∧ 0.154818*x ≤ c ∧ 0.1777815*x ≤ d ∧
    (0.089^2+0.093682^2/2)*x+0.024286*a+0.029105*b+0.015490*c+0.030437*d ≤
      credit V 0.193+0.089^2*x := by
  have hr {l u : ℝ} (h : 0 < l) (hu : l < u) (he : u ≤ 0.4) :=
    And.intro (slope_price V h hu he) (price_credit V hu)
  have ha := hr (l:=0.093682) (u:=0.117968) (by norm_num) (by norm_num) (by norm_num)
  have hb := hr (l:=0.117968) (u:=0.147073) (by norm_num) (by norm_num) (by norm_num)
  have hc := hr (l:=0.147073) (u:=0.162563) (by norm_num) (by norm_num) (by norm_num)
  have hd := hr (l:=0.162563) (u:=0.193) (by norm_num) (by norm_num) (by norm_num)
  have hi := basic V (x:=0.093682) (by norm_num)
  have hs := saved_le V
  norm_num [rate,cut,num,D] at *
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith


/-- The four successive prices cover the interval from 0.093682 to
0.193. In either case of the cap the linear constraints imply the
same strict lower bound. -/
theorem joint : 0.0038684 < credit V 0.193 + 0.089^2*saved V := by
  have ha := compare V
  have hb := budget V
  have hc := saved_nonneg V
  norm_num [form,Finset.sum_range_succ,f0,f1,f2,f3,f4,f5,g0,g1,g2,g3,g4,g5,
    weight,ratio,num,pivot,D] at ha
  norm_num at hb ⊢
  rcases ha with h|h <;> linarith

end
end Shannon.Probe.Bin
