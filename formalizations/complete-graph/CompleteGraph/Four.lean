module

public import CompleteGraph.Return
public import Shannon.SunCertificate

@[expose] public section

/-!
# Cancelling the binary factor in the return

The secant through (0,1) uses ordinary convexity of a single simultaneous
valuation. A lower bound at any one binary input u is sufficient.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Target

theorem secant {T : Graph} (V : Global T) {u x y : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u*y ≤ x) :
    u*y + x*(F u-1) ≤ u*S V x y := by
  have ho : S V 0 1 ≤ 1 := by
    have he := ordered.upper V (w := ![0,1]) (by intro i; fin_cases i <;> norm_num)
    simpa [S,Fin.sum_univ_two] using he
  have H : x * S V u 1 ≤ u * S V x y + (x-u*y) * S V 0 1 := by
    unfold S
    rw [← ordered.scale V _ hx]
    refine ordered.mix V ?_ ?_ hu (sub_nonneg.mpr h) ?_
    · intro i
      fin_cases i <;> assumption
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> simp
      linarith
  linarith only [H, mul_le_mul_of_nonneg_left (F_le V u) hx,
    mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr h)]

/-- The same estimate for the binary capacity itself. -/
theorem F_secant {u x : ℝ} (hu : 0 ≤ u) (h : u ≤ x) :
    u + x*(F u-1) ≤ u*F x := by
  rw [F_exact x]
  simpa only [mul_one] using secant (global_exists (Binary.sun x)).some hu
    (hu.trans h) zero_le_one (by simpa using h : u*1 ≤ x)

/-- A certificate for the four-letter capacity using any weighted binary lower bound. -/
theorem four_of_binary {u t f : ℝ} (hu : 0 < u) (ht : 0 < t) (hf : f ≤ F u)
    (hr : u * (2*t+4) ≤ 4*t)
    (hs : u * (t*(2*t+1)) ≤ u*(2*t+4) + 4*t*(f-1)) :
    2*t+1 ≤ k 4 ^ 2 := by
  obtain ⟨V⟩ := global_exists (graph 4)
  have hz : 0 < 2*t+1 := by positivity
  have h : t*(2*t+1) ≤ S V (4*t) (2*t+4) := by
    apply le_of_mul_le_mul_left _ hu
    refine le_trans hs (le_trans ?_ (secant V hu.le (by positivity) (by positivity) hr))
    gcongr
  have hb := Thirteen.return_bound t 1 ht zero_lt_one V
  rw [k_exact V, mul_one] at hb
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (s_right V t 1))
  have h2 : (2*t+1)*S V t 1 = S V (t*(2*t+1)) (2*t+1) := by
    rw [Target.S_scale V _ _ (mul_pos ht hz).le hz, mul_div_cancel_right₀ _ hz.ne']
  rw [h2]
  exact (s_mono V ((mul_pos ht hz).le.trans h) hz.le h le_rfl).trans hb

theorem solstice : 1.58627520998283678947690703086481 < F 1 := by
  rw [F_one]
  exact Flower.record

/-- Closed form obtained by using the unit binary input. -/
theorem four_closed :
    let q := 4*capacity S2 - 3
    1 + (q + Real.sqrt (q^2 + 32))/2 ≤ k 4 ^ 2 := by
  let q := 4*capacity S2 - 3
  let a := Real.sqrt (q^2 + 32)
  let t := (q+a)/4
  have hq : 3 ≤ q := by
    have h := solstice
    rw [F_one] at h
    unfold q
    linarith
  have ha : a ^ 2 = q^2 + 32 := Real.sq_sqrt (by positivity)
  have ht : 2 ≤ t := by
    have hr : 5 ≤ a := by nlinarith [Real.sqrt_nonneg (q^2 + 32)]
    unfold t
    linarith
  have he : 2*t^2 - q*t - 4 = 0 := by
    unfold t
    linarith only [ha]
  have H : 2*t+1 ≤ k 4 ^ 2 := by
    apply four_of_binary zero_lt_one (by linarith : 0 < t) F_one.ge
    · linarith
    · unfold q at he
      linarith
  change 1 + (q+a)/2 ≤ _
  unfold t at H
  linarith

/-- The audited unit-weight input and the thirteen literal words. -/
theorem four_unit : 2.44100265 < k 4 := by
  have hf : 1.5862752099 ≤ F 1 := by linarith [solstice]
  have h := four_of_binary zero_lt_one (by norm_num : (0:ℝ) < 2.47924697) hf
    (by norm_num) (by norm_num)
  nlinarith [k_pos 4]

end Shannon.Complete
