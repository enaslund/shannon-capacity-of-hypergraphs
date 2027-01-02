module

public import Shannon.Spare.Single
public import Shannon.Trade

@[expose] public section

/-! # The common two-arc coefficient and the joint integral in (21) -/

namespace Shannon.Probe.Spare
noncomputable section
open Set MeasureTheory intervalIntegral

variable [regime : Policy] (V : Prices)

def offers := insert (0:ℝ)
  ((fun f => (Mask.gain f-3*bonus V f)/(1+bonus V f)) '' Ioc (0:ℝ) 0.193)

def eta := sSup (offers V)

lemma nonneg {f : ℝ} (hf : f ∈ Ioc (0:ℝ) 0.193) : 0 ≤ bonus V f :=
  (mul_nonneg hf.1.le (coeff_nonneg V)).trans
    (bonus_lower V hf.1 (by linarith [hf.2]))

lemma bounded : BddAbove (offers V) := by
  refine ⟨1,?_⟩
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · exact zero_le_one
  have h := nonneg V hf
  rw [div_le_one (by linarith)]
  have hd : 0 < 4-6*f := by linarith [hf.2]
  unfold Mask.gain
  linarith [hf.2,div_nonneg (sq_nonneg f) hd.le]

lemma positive : 0 ≤ eta V := le_csSup (bounded V) (.inl rfl)

lemma controls {e w : ℝ} (he : 0 < e) (hw : 1 ≤ w)
    (h : ∀ f ∈ Ioc (0:ℝ) 0.4, 1+e*((Mask.gain f-3*bonus V f)/(1+bonus V f)) ≤ w) :
    1+e*eta V ≤ w := by
  rw [← le_sub_iff_add_le',mul_comm,← le_div_iff₀ he]
  apply csSup_le (show (offers V).Nonempty from ⟨0,.inl rfl⟩)
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · exact div_nonneg (sub_nonneg.mpr hw) he.le
  rw [le_div_iff₀ he,mul_comm,le_sub_iff_add_le']
  exact h f ⟨hf.1,by linarith [hf.2]⟩

def a (f : ℝ) := f-f^2/(4-6*0.193)

def line (y t : ℝ) := (t-0.075)/3.075 + (0.075-y)*(t+3)/3.075^2

omit regime in
lemma tangent {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    line y t ≤ (t-y)/(3+y) := by
  rw [le_div_iff₀ (by linarith),line]
  have h := mul_nonneg (sq_nonneg (0.075-y)) (by linarith : 0 ≤ t+3)
  norm_num at h ⊢
  linarith only [h]

lemma pointwise {f : ℝ} (hf : f ∈ Ioc (0:ℝ) 0.193) :
    line (eta V) (a f) ≤ bonus V f := by
  have ht : 0 ≤ a f := by
    unfold a
    rw [sub_nonneg,div_le_iff₀ (by norm_num)]
    nlinarith [hf.1,hf.2]
  have hd : a f ≤ Mask.gain f := by
    unfold a Mask.gain
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg f)
      (by norm_num) (by linarith [hf.2]))
  have hb : (Mask.gain f-3*bonus V f)/(1+bonus V f) ≤ eta V :=
    le_csSup (bounded V) (.inr ⟨f,hf,rfl⟩)
  rw [div_le_iff₀ (by linarith [nonneg V hf])] at hb
  have hp := positive V
  apply (tangent hp ht).trans
  rw [div_le_iff₀ (by linarith)]
  linarith
omit regime in
lemma integral (y : ℝ) :
    let T := (0.193^2-0.140^2)/2 - (0.193^3-0.140^3)/(3*(4-6*0.193))
    (∫ t in (0.140:ℝ)..0.193, line y (a t)) =
      (T-0.075*(0.193-0.140))/3.075+(0.075-y)*(T+3*(0.193-0.140))/3.075^2 := by
  have h : Continuous a := by unfold a; fun_prop
  have hi : Continuous (fun x => x^2 : ℝ → ℝ) := by fun_prop
  unfold line
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (h.intervalIntegrable _ _) intervalIntegrable_const]
  unfold a
  rw [intervalIntegral.integral_sub intervalIntegrable_id
    ((hi.intervalIntegrable _ _).div_const _),intervalIntegral.integral_div,integral_id,integral_pow]
  simp only [intervalIntegral.integral_const,smul_eq_mul]
  norm_num

theorem estimate : 0.0033615 < credit V 0.193 + 0.089^2*eta V := by
  have ht := integral_mono_on_of_le_Ioo (μ := volume) (a := 0.140) (b := 0.193)
    (by norm_num) (f := fun t => line (eta V) (a t))
    (Continuous.intervalIntegrable (by unfold line a; fun_prop) _ _)
    (bonus_mono V).intervalIntegrable (fun t h => pointwise V ⟨by linarith [h.1],h.2.le⟩)
  rw [integral,← integral_interval_sub_left (a := 0) (bonus_mono V).intervalIntegrable
    (bonus_mono V).intervalIntegrable] at ht
  have h₁ := basic V (x := 0.140) (by norm_num)
  have h₂ := joint_credit V
  have h₃ := positive V
  unfold credit at *
  norm_num at *
  linarith

end
end Shannon.Probe.Spare
