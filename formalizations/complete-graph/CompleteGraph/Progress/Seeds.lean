module

public import CompleteGraph.Progress.Price
public import CompleteGraph.Records

@[expose] public section

/-! Small-alphabet inputs and log comparisons for the improved rate. -/

noncomputable section
namespace Shannon.Complete.Growth.Curve
open Real Flower.Stream

theorem finite_cost (a t : ℕ)
    (h : 0 < a ∧ 10 ≤ t ∧
      (ratio 10000 a).loss*10^8 + 158496251*(ratio 10 t).loss <
      223644528*10^15 + (ratio 10000 a).gain*10^8 + 158496251*(ratio 10 t).gain) :
    (a:ℝ)/10000 < 9.36 * ((t:ℝ)/10)^(-p) := by
  obtain ⟨ha,ht,e⟩ := h
  have ht' : 0 < t := by omega
  have h₁ : 1 ≤ (t:ℝ)/10 := (one_le_div (by norm_num)).mpr (by exact_mod_cast ht)
  have h₂ := zero_lt_one.trans_le h₁
  rw [rpow_neg h₂.le,← div_eq_mul_inv,lt_div_iff₀ (rpow_pos_of_pos h₂ _)]
  apply target (by positivity) h₁
  have real : ((ratio 10000 a).loss:ℝ)*10^8 + 158496251*(ratio 10 t).loss <
      223644528*10^15 + (ratio 10000 a).gain*(10:ℝ)^8 + 158496251*(ratio 10 t).gain := by
    exact_mod_cast e
  have ax := ratio_le (by decide : 0 < (10000:ℕ)) ha
  have ty := ratio_le (by decide : 0 < (10:ℕ)) ht'
  rw [log_div (by positivity) (by norm_num),log_div (by positivity) (by norm_num)]
  norm_num only [P,precision,Nat.cast_ofNat,Nat.cast_pow] at ax ty ⊢
  linarith only [ax,ty,real]

theorem finite_seed (n a : ℕ) (lo : 4 ≤ n) (hi : n ≤ 512)
    (h : 0 < lowerDigits n ∧ 1151292546650000 + (ratio (lowerDigits n) (10^9)).loss ≤
      (ratio (lowerDigits n) (10^9)).gain + a*10^11) :
    deficit n ≤ (a:ℝ)/10000 := by
  have hu := log_lt_log (by have := h.1; positivity) (lower_table lo hi)
  have hl := ratio_le h.1 (by decide : 0 < (10:ℕ)^9)
  have he : (1151292546650000:ℝ) + (ratio (lowerDigits n) (10^9)).loss ≤
      (ratio (lowerDigits n) (10^9)).gain + a*(10:ℝ)^11 := by exact_mod_cast h.2
  rw [log_div (by exact_mod_cast h.1.ne') (by norm_num)] at hu
  norm_num only [precision,Nat.cast_pow,Nat.cast_ofNat] at hl he hu
  unfold deficit
  linarith only [LogBounds.ten.2,hu,hl,he]

theorem eight : deficit 8 ≤ 0.141 := by
  have h := finite_seed 8 1410 (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem seven : deficit 7 < 9.36 * ((7:ℝ)+6)^(-p) := by
  have h := (finite_seed 7 1604 (by decide) (by decide) (by decide +kernel)).trans_lt
    (finite_cost 1604 130 (by decide +kernel))
  norm_num at h ⊢
  exact h

theorem short {n : ℕ} (lo : 4 ≤ n) (hi : n < 7) :
    deficit n < 9.36 * ((n:ℝ)+5.6)^(-p) := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl|rfl|rfl
  · have h := (finite_seed 4 2590 lo (by decide) (by decide +kernel)).trans_lt
      (finite_cost 2590 96 (by decide +kernel))
    norm_num at h ⊢
    exact h
  · have h := (finite_seed 5 2170 lo (by decide) (by decide +kernel)).trans_lt
      (finite_cost 2170 106 (by decide +kernel))
    norm_num at h ⊢
    exact h
  · have h := (finite_seed 6 1850 lo (by decide) (by decide +kernel)).trans_lt
      (finite_cost 1850 116 (by decide +kernel))
    norm_num at h ⊢
    exact h

end Shannon.Complete.Growth.Curve
