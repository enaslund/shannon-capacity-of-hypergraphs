module

public import Shannon.Branched.Iteration
public import Shannon.Branched.Figures

@[expose] public section

/-! # Rounding the six final entries to billionths -/

namespace Shannon.Probe.Bin
noncomputable section
open MeasureTheory intervalIntegral Alphabet

lemma good : ∀ r ∈ steps, r.good := by
  norm_num [steps,Row.good,Row.valid,Row.sound,Row.ext,Row.e,cut,pivot,D,N]

lemma losses :
    totalLoss false steps ≤ 0.000345 ∧
    totalLoss true steps ≤ 0.000127 := by
  norm_num [totalLoss,loss,speed,steps,Row.stretch,error,Row.speed,Row.scale,
    Row.ext,Row.e,num,len,N,D]

variable [regime : Policy] (V : Prices)

lemma bonus_le (t : ℝ) : bonus V t ≤ 1 := by
  have h : V.pay full (band 0 (1+t)) ≤ 1 :=
    (V.pay_upper (band_open _ _).measurableSet).trans measureReal_le_one
  unfold bonus
  linarith

lemma price_le {l u : ℝ} (h : l < u) : price V l u ≤ 2 := by
  have hg := integral_mono_on_of_le_Ioo (μ := volume) h.le (bonus_mono V).intervalIntegrable
    intervalIntegrable_const (fun t _ => bonus_le V t)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hg
  unfold price
  linarith [(div_le_one (sub_pos.mpr h)).mpr hg]

lemma weight_lower {j : ℕ} (h : j < 6) : -1 ≤ weight V 1 j := by
  have hc : saved V ≤ 2 := by
    have hb := bonus_le V (1/2)
    unfold bonus at hb
    linarith only [hb,saved_le V,slope V (e:=1/2) (by norm_num) le_rfl,
      V.band_value (q := 1+1/2) (e := 1/2) le_rfl]
  rcases lt_or_ge j 2 with hj|hj
  · interval_cases j <;> norm_num [weight,ratio]
    linarith
  have hu : 1 ≤ num (pivot j) := by interval_cases j <;> norm_num [num,pivot,D]
  have hg : num (cut j) < num (cut (j+1)) := by interval_cases j <;> norm_num [cut,num,D]
  have hr : rate V j ≤ 2 := price_le V hg
  simp only [weight,ratio,ite_eq_right (show j ≠ 0 by omega),ite_eq_right (show j ≠ 1 by omega)]
  have hx : rate V j / num (pivot j) ≤ 2 :=
    (div_le_iff₀ (zero_lt_one.trans_le hu)).mpr (by linarith)
  linarith

omit regime in
lemma rounding {u : ℕ} (hu : 0 < u) (a : ℕ) {w : ℝ} (hw : -1 ≤ w) :
    w*(↑(a*1000000000/u):ℝ)/1000000000 ≤ w*a/u + 1/1000000000 := by
  let b := a*1000000000/u
  let r := a*1000000000%u
  have he : (r:ℝ)+u*b=(a:ℝ)*1000000000 := by exact_mod_cast Nat.mod_add_div (a*1000000000) u
  have hr : (r:ℝ) ≤ u := by exact_mod_cast (Nat.mod_lt _ hu).le
  change w*b/_ ≤ _
  field_simp
  linarith only [congrArg (w*·) he,mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (r:ℝ)),hr]

lemma readout (m : Bool) :
    form (weight V 1) (amount m) / 1000000000 ≤
      2.125/(2+saved V)*(gross V m steps+totalLoss m steps)+6/1000000000 := by
  apply le_trans _ (add_le_add (final_bound good V m) le_rfl)
  unfold form
  rw [Finset.sum_div,Finset.sum_div]
  refine (Finset.sum_le_sum (s := Finset.range 6) (fun j hj =>
    rounding (denominator good m) (test m steps j)
      (weight_lower V (Finset.mem_range.mp hj)))).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_num

end
end Shannon.Probe.Bin
