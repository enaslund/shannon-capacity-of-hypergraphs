module

public import CompleteGraph.Advance

@[expose] public section

/-!
# Seven rational endpoints for the growth estimate

Logarithms of reciprocals give upper bounds on powers below 1.
The endpoints are shared between adjacent segments.
-/

noncomputable section
namespace Shannon.Complete.Growth

open Real LogBounds

theorem power_upper {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : a ≤ log x⁻¹) (hu : log y⁻¹ ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1.63092975*a) : x^β ≤ y := by
  rw [← log_le_log_iff (rpow_pos_of_pos hx _) hy,log_rpow hx]
  rw [log_inv] at hl hu
  have h : 1.63092975 ≤ β := by unfold β; linarith only [δ_bounds.1]
  have hm := mul_le_mul h hl ha (by linarith)
  linarith only [hm,hb,hu]

theorem e105 : (0.105:ℝ)^β ≤ 0.02532963 := by
  have l := lower 1000 105 2253794928000000 (by decide +kernel)
  have u := upper 100000000 2532963 3675780423000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 2.253794928) (b := 3.675780423) <;> norm_num <;> assumption

theorem e151 : (0.151:ℝ)^β ≤ 0.04581094 := by
  have l := lower 1000 151 1890475441000000 (by decide +kernel)
  have u := upper 100000000 4581094 3083232353000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.890475441) (b := 3.083232353) <;> norm_num <;> assumption

theorem e180 : (0.180:ℝ)^β ≤ 0.06101012 := by
  have l := lower 1000 180 1714798427000000 (by decide +kernel)
  have u := upper 100000000 6101012 2796715528000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.714798427) (b := 2.796715528) <;> norm_num <;> assumption

theorem e18232 : (0.18232:ℝ)^β ≤ 0.06229781 := by
  have l := lower 100000 18232 1701991893000000 (by decide +kernel)
  have u := upper 100000000 6229781 2775829007000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.701991893) (b := 2.775829007) <;> norm_num <;> assumption

theorem e189 : (0.189:ℝ)^β ≤ 0.06606328 := by
  have l := lower 1000 189 1666008263000000 (by decide +kernel)
  have u := upper 100000000 6606328 2717142209000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.666008263) (b := 2.717142209) <;> norm_num <;> assumption

theorem e225 : (0.225:ℝ)^β ≤ 0.08779207 := by
  have l := lower 1000 225 1491654876000000 (by decide +kernel)
  have u := upper 100000000 8779207 2432784102000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.491654876) (b := 2.432784102) <;> norm_num <;> assumption

theorem e315 : (0.315:ℝ)^β ≤ 0.15197768 := by
  have l := lower 1000 315 1155182639000000 (by decide +kernel)
  have u := upper 100000000 15197768 1884021612000000 (by decide +kernel)
  norm_num at l u
  apply power_upper (a := 1.155182639) (b := 1.884021612) <;> norm_num <;> assumption

end Shannon.Complete.Growth
