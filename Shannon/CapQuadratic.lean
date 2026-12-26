module

public import Shannon.Target

@[expose] public section

/-!
# A finite-length correction for a small third letter

We need estimates for three fixed ranges of the exceptional mass.
Round p/z to the nearest integer. Midpoint subdivision bounds the loss in the
logarithm. Keep the cubic term when exponentiating.
-/
noncomputable section
namespace Shannon.CapFull

/-- The logarithmic consequence of a uniform product comparison. -/
def ProductBound (p z r : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → p*(1+Real.log (n*z/p)) ≤ n*Real.log r

private lemma rounded {p z : ℝ} (hp : 0.925 ≤ p) (hz : 0 < z) (hz' : z ≤ 1/16) :
    ∃ n : ℕ, 0 < n ∧ -(z/2) ≤ n*z-p ∧ n*z-p ≤ z/2 := by
  have h : 1 ≤ p/z := (le_div_iff₀ hz).mpr (by linarith)
  let n := ⌊p/z+1/2⌋₊
  refine ⟨n,Nat.floor_pos.mpr (by linarith),?_⟩
  have h₁ : (n:ℝ) ≤ p/z+1/2 := Nat.floor_le (by linarith)
  have h₂ : p/z+1/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have e := div_mul_cancel₀ p hz.ne'
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ hz.le,
    mul_lt_mul_of_pos_right h₂ hz,e]

private lemma one_factor {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    w-(w-p)^2/w ≤ p*(1+Real.log (w/p)) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hp hw)
  rw [← inv_div,Real.log_inv,inv_div] at h
  have h₁ : w-(w-p)^2/w = p*(2-p/w) := by field_simp; ring
  rw [h₁]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-- Uniform upper bound for the logarithmic loss when both arguments
are at least 0.89. Splitting the interval at its midpoint improves the
quadratic coefficient without a series approximation to the logarithm. -/
private def Loss (c : ℝ) : Prop :=
  ∀ {w p : ℝ}, 0.89 ≤ w → 0.89 ≤ p →
    w - p*(1 + Real.log (w/p)) ≤ c*(w-p)^2

private lemma coarse : Loss 1.125 := by
  intro w p hw hp
  have hw' : 0 < w := by linarith
  have h := one_factor (show 0 < p by linarith) hw'
  have t : (w-p)^2/w ≤ 1.125*(w-p)^2 := by
    rw [div_le_iff₀ hw']
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (w-p)), sq_nonneg (w-p)]
  linarith

private lemma cross {w m : ℝ} (hw : 0.89 ≤ w) (hm : 0.89 ≤ m) :
    (w-m)*Real.log (w/m) ≤ 1.125*(w-m)^2 := by
  have hw' : 0 < w := by linarith
  have hm' : 0 < m := by linarith
  rcases le_total m w with h|h
  · have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hw' hm'))
      (sub_nonneg.mpr h)
    refine u.trans ?_
    rw [div_sub_one hm'.ne',← mul_div_assoc,div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (w-m)),sq_nonneg (w-m)]
  · have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hm' hw'))
      (sub_nonneg.mpr h)
    rw [← inv_div,Real.log_inv,inv_div,div_sub_one hw'.ne',← mul_div_assoc] at u
    have t : (m-w)*(m-w)/w ≤ 1.125*(w-m)^2 := by
      rw [div_le_iff₀ hw']
      linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (w-m)),sq_nonneg (w-m)]
    linarith only [u,t]

private lemma halve {c : ℝ} (h : Loss c) : Loss (c/2+1.125/4) := by
  intro w p hw hp
  let m := (w+p)/2
  have hm : 0.89 ≤ m := by unfold m; linarith
  have a := h hw hm
  have b := h hm hp
  have d := cross hw hm
  have e : Real.log (w/p) = Real.log (w/m) + Real.log (m/p) := by
    have hw' : w ≠ 0 := by linarith
    have hp' : p ≠ 0 := by linarith
    have hm' : m ≠ 0 := by linarith
    rw [Real.log_div hw' hp', Real.log_div hw' hm', Real.log_div hm' hp']
    ring
  rw [e]
  unfold m at a b d ⊢
  linarith only [a,b,d]

private lemma error {z w p : ℝ} (hz : 0 < z) (hz' : z ≤ 1/16)
    (hp : 0.925 ≤ p) (h₁ : -(z/2) ≤ w-p) (h₂ : w-p ≤ z/2) :
    w * (1-z^2/6) ≤ p*(1+Real.log (w/p)) := by
  have hw : 0.89 ≤ w := by linarith
  have h₃ : (w-p)^2 ≤ z^2/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  have h := halve (halve (halve (halve (halve coarse)))) hw (show 0.89 ≤ p by linarith)
  linarith only [h,h₃,mul_le_mul_of_nonneg_right hw (sq_nonneg z),sq_nonneg z]

theorem quadratic {p z r : ℝ} (hp : 0.925 ≤ p) (hz : 0 < z) (hz' : z ≤ 1/16)
    (hr : 0 < r) (h : ProductBound p z r) :
    1 + z + 0.499*z^2 ≤ r := by
  obtain ⟨n,hn,h₁,h₂⟩ := rounded hp hz hz'
  have h₃ := (error hz hz' hp h₁ h₂).trans (h n hn)
  rw [mul_assoc] at h₃
  have h₄ := le_of_mul_le_mul_left h₃ (Nat.cast_pos.mpr hn)
  have h₅ : 0.9993 ≤ 1-z^2/6 := by nlinarith
  have h₆ : 0 ≤ z*(1-z^2/6) := mul_nonneg hz.le (by linarith)
  have h₇ := Real.sum_le_exp_of_nonneg h₆ 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₇
  have pow (k : ℕ) := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 0.9993*z)
    (show 0.9993*z ≤ z*(1-z^2/6) by nlinarith) k
  apply le_trans _ (h₇.trans ((Real.exp_le_exp.mpr h₄).trans (Real.exp_log hr).le))
  linarith only [pow 2,pow 3,mul_le_mul_of_nonneg_right hz' (sq_nonneg z),sq_nonneg z]

theorem tip {p z r : ℝ} (hp : 0.926 ≤ p) (hz : 0 < z) (hz' : z ≤ 1/16)
    (hr : 0 < r) (h : ProductBound p z r) :
    (0.02404625 ≤ z → 1 + 1.011999078*z ≤ r) ∧
    (0.012023125 ≤ z → 1 + 1.005999539*z ≤ r) ∧
    (0.096185/68 ≤ z → 1 + 1.000705828*z ≤ r) := by
  have hq := quadratic (by linarith : 0.925 ≤ p) hz hz' hr h
  refine ⟨fun l => ?_,fun l => ?_,fun l => ?_⟩
  all_goals linarith only [hq,mul_le_mul_of_nonneg_right l hz.le,hz]

end Shannon.CapFull
