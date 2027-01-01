module

public import CompleteGraph.Advance
public import CompleteGraph.Four

@[expose] public section

/-!
# A uniform numerical form of the rate

Starting from the four-letter estimate buys a shift of five more
letters even after rounding the constant.
-/

noncomputable section
namespace Shannon.Complete.Growth
open Real LogBounds

theorem initial : deficit 4 < 0.26 := by
  have h := lower 244 100 891990000000000 (by decide +kernel)
  have v := log_le_log (by norm_num : (0:ℝ) < 2.44)
    (show (2.44:ℝ) ≤ k 4 by linarith only [four_unit])
  norm_num at h v
  unfold deficit
  linarith only [h,v,ten.2]

theorem head_start : 9 * (0.38027 * δ) ≤ (0.26:ℝ)^(-δ) := by
  have h := lower 100 26 1347000000000000 (by decide +kernel)
  have u := upper 22 10 789000000000000 (by decide +kernel)
  norm_num at h u
  refine le_trans (b := (2.2:ℝ)) (by linarith only [δ_bounds.2]) ?_
  apply le_rpow_of_log_le (by norm_num)
  have hm : 1.347 ≤ log (0.26:ℝ)⁻¹ := by norm_num; exact h
  have k := mul_le_mul δ_bounds.1 hm (by norm_num) δ_pos.le
  rw [log_inv] at k
  norm_num
  linarith only [u,k]

theorem rounded : (0.38027 * δ)^(-(log 3 / log 2)) < 9.6065 := by
  have hd := δ_pos
  have l := lower 96065 10000 2262439000000000 (by decide +kernel)
  have u := upper 10000000 2399236 1427435000000000 (by decide +kernel)
  have w : log (0.2399236:ℝ)⁻¹ ≤ 1.427435 := by norm_num at u ⊢; exact u
  rw [log_inv] at w
  have v : 2.262439 ≤ log (9.6065:ℝ) := by norm_num at l ⊢; exact l
  rw [← log_lt_log_iff (rpow_pos_of_pos (by positivity) _) (by norm_num),
    log_rpow (by positivity),← exponent,inv_neg,neg_mul,← mul_neg,inv_mul_lt_iff₀ hd]
  have hh : (0.2399236:ℝ) ≤ 0.38027 * δ := by linarith only [δ_bounds.1]
  linarith only [log_le_log (by norm_num) hh,w,
    mul_le_mul δ_bounds.1 v (by norm_num) δ_pos.le]

theorem shifted (law : Envelope 0.38027 0.315) {n : ℕ} (hn : 4 ≤ n) :
    deficit n < 9.6065 * ((n:ℝ)+5)^(-(log 3/log 2)) := by
  have hd := δ_pos
  have h : deficit n < (0.38027*δ*((n:ℝ)+5))^(-(log 3/log 2)) := by
    refine deficit_of_inverse (by positivity) fun pos => ?_
    have q := law.accumulate (by decide) hn initial (by norm_num) pos
    push_cast at q
    linarith only [q,head_start]
  rw [mul_rpow (by positivity) (by positivity)] at h
  exact h.trans (mul_lt_mul_of_pos_right rounded (by positivity))

end Shannon.Complete.Growth
