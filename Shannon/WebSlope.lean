module

public import Shannon.CapComplete

@[expose] public section

/-!
# A simultaneous rare-letter slope for the extended payment

A finite maximum supplies a single maximizing integer.
The top endpoint supplies an explicit positive lower bound. Its competitors
supply the paid log inequalities, all with the same slope. The maximizing
frequency itself gives the uniform product bound needed for the selectors.
-/
namespace Shannon.Web
open Tensor (Global)
open Target Ledger CapFull

def slopeLine (i : ℕ) : Expr :=
  if 925000000000 ≤ i ∧ i ≤ 10^12 then
    let p := frac i
    let a := add (unit 2) (qlog (p/2.7182818286))
    let b := add (add (unit 1) (unit (2*i+10))) (qlog (1/3))
    CapPrice.residual (add a (scale p⁻¹ b)) 3
  else []

noncomputable section
variable {V : Global cap} {h x : ℝ → ℝ} {η k : ℝ}

def supports (η k : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ i : ℕ, 925000000000 ≤ i ∧ i ≤ 10^12 → rate η (freq i) (h (freq i)) ≤ k) ∧
  ∃ i : ℕ, (925000000000 ≤ i ∧ i ≤ 10^12) ∧ rate η (freq i) (h (freq i)) = k

private lemma range_freq {i : ℕ} (hi : 925000000000 ≤ i ∧ i ≤ 10^12) :
    0.925 ≤ freq i ∧ freq i ≤ 1 := by
  have hl : (925000000000:ℝ) ≤ i := by exact_mod_cast hi.1
  have hu : (i:ℝ) ≤ 10^12 := by exact_mod_cast hi.2
  unfold freq
  constructor <;> linarith

theorem simultaneous (lower : 2.24221200302626536194525780435111 < capacity C3)
    (M : MinProfile (Binary.s V) h x) (hη : 0.350437 ≤ η)
    (hi : capacity C3 ≤ 2.242214) (L : CapShell.Layers V η) :
    ∃ k, k ∈ Set.Icc (0.096354:ℝ) 0.25 ∧ supports η k h ∧
      ∃ p ∈ Set.Icc (0.925:ℝ) 1, ∀ t : ℝ, 0 < t →
        ProductBound p (k*t) (Target.K V (1/2) (1/2) t) := by
  let rates (i : ℕ) := rate η (freq i) (h (freq i))
  let indices := Finset.Icc 925000000000 (10^12 : ℕ)
  have mem : 10^12 ∈ indices := Finset.mem_Icc.mpr ⟨by norm_num,le_rfl⟩
  obtain ⟨j,hj,largest⟩ := Finset.exists_max_image indices rates ⟨_,mem⟩
  have hs : supports η (rates j) h :=
    ⟨fun _ hh => largest _ (Finset.mem_Icc.mpr hh), j, Finset.mem_Icc.mp hj, rfl⟩
  have hp := range_freq (Finset.mem_Icc.mp hj)
  have hpos : 0 < η := by linarith
  have test (t : ℝ) (ht : 0 < t) :
      ProductBound (freq j) (rates j*t) (Target.K V (1/2) (1/2) t) :=
    rate_test M hpos L (by linarith) hp.2 ht
  refine ⟨rates j,⟨?_,rate_small hp.1 hp.2 (by linarith) (test _ (by norm_num))⟩,
    hs,freq j,hp,test⟩
  refine le_trans ?_ (largest _ mem)
  have gc : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  unfold rates
  rw [show freq (10^12) = 1 by norm_num [freq],M.one,rate,zero_mul,add_zero,div_one,
      ← Real.log_div gc.ne' (by norm_num),Real.exp_log (by positivity)]
  rw [← mul_div_assoc η (1:ℝ),mul_one,div_mul_div_comm,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul hη lower.le (by norm_num) hpos.le,Real.exp_one_lt_d9]

theorem slope_ok {ψ : ℕ → ℝ} (G : Good V h x ψ)
    (ht : ψ 1 = rightBound (capacity C3)) (he : ψ 2 = rightBound η)
    (hk : ψ 3 = rightBound k) (hp : 0 < η) (hs : supports η k h) (i : ℕ) :
    value ψ (slopeLine i) ≤ 0 := by
  unfold slopeLine
  split
  next hi =>
    have d : 0 < freq i := by linarith [(range_freq hi).1]
    have p : 0 < frac i := by
      apply (Rat.cast_pos (K := ℝ)).mp
      rwa [cast_frac]
    have hl := Real.log_le_log (rate_pos hp d (h (freq i))) (hs.1 i hi)
    rw [rate_log hp d] at hl
    have bound : 1 ≤ Real.log 2.7182818286 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have lc : Real.log (freq i/2.7182818286) ≤ Real.log (freq i)-1 := by
      rw [Real.log_div d.ne' (by norm_num)]
      linarith
    have t : rightBound η + rightBound (freq i/2.7182818286) +
        (rightBound (capacity C3) + h (freq i) - rightBound 3)/freq i ≤ rightBound k := by
      have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
      unfold rightBound
      field_simp
      field_simp at hl
      linarith only [hl,mul_le_mul_of_nonneg_right lc d.le]
    have a := (qlog_ok G.zero (div_pos p (by norm_num : (0:ℚ) < 2.7182818286))).2
    have b := (qlog_ok G.zero (by norm_num : (0:ℚ) < 1/3)).2
    rw [Rat.cast_div,cast_frac] at a
    push_cast at a b
    rw [show ((1:ℝ) / 3) = 3⁻¹ by rw [one_div],rightBound,Real.log_inv,neg_div,← rightBound] at b
    have u := add_le_add (add_le_add (le_refl (rightBound η)) a)
      (div_le_div_of_nonneg_right
        (add_le_add (le_refl (rightBound (capacity C3) + h (freq i))) b) d.le)
    simp only [CapPrice.residual,value_add,value_unit,value_scale,he,hk,ht,G.hval,
      Rat.cast_inv,Rat.cast_neg,Rat.cast_one,cast_frac,inv_mul_eq_div,neg_one_mul,← sub_eq_add_neg]
    exact sub_nonpos.mpr (u.trans (by simpa only [sub_eq_add_neg] using t))
  simp [value]

end

/-- The slope chosen in the proof works at a single maximizing frequency. -/
def Tested (V : Global cap) (k : ℝ) : Prop :=
  ∃ p ∈ Set.Icc (0.925:ℝ) 1, ∀ t : ℝ, 0 < t →
    CapFull.ProductBound p (k*t) (Target.K V (1/2) (1/2) t)

end Shannon.Web
