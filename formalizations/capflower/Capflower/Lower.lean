module

public import Capflower.Power
public import Capflower.Certificate

@[expose] public section

/-!
# A capflower lower bound in terms of the capset capacity

The rational bound is strongest near the known capset lower bounds.
The fourth root is stronger for higher inputs, including 2.3.
-/

namespace Shannon
open Capflower Target Tensor
local notation "Θ" => capacity

/-- The strict rational comparison at the true capset capacity. -/
theorem capflower_rational :
    4613 * Θ C3 / (2866 * Θ C3 + 1) < Θ CF := by
  obtain ⟨V⟩ := global_exists cf
  have h := Certificate.normalized V
  have hg := V.pos cap
  have hΓ := zero_lt_one.trans_le (one_le_capacity C3_diag)
  rw [← exact_cf V]
  calc
    _ ≤ 4613 * V.val cap / (2866 * V.val cap + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [cap_le V]
    _ < _ := by
      rw [div_lt_iff₀ (by positivity)]
      unfold d at h
      field_simp at h
      linarith only [h]

/-- Any positive lower bound for Θ(C₃) can be substituted directly. -/
theorem capflower_of_capset {g : ℝ} (hg : 0 < g) (le : g ≤ Θ C3) :
    max (4613 * g / (2866 * g + 1)) (Real.sqrt (Real.sqrt (85 * g / 29))) < Θ CF := by
  have hΓ := hg.trans_le le
  apply max_lt
  · refine lt_of_le_of_lt ?_ capflower_rational
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [le]
  · have hc := zero_lt_one.trans_le (one_le_capacity CF_diag)
    rw [Real.sqrt_lt' hc,Real.sqrt_lt' (by positivity),div_lt_iff₀ (by norm_num),
      ← pow_mul,mul_comm _ (29 : ℝ)]
    exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 85)).trans_lt capflower_power

/-- The binary capset bound suffices for the first decimal corollary. -/
theorem capflower_lower (h : 2 ≤ Θ C3) : 1.60923007 < Θ CF :=
  lt_trans (by norm_num) (max_lt_iff.mp (capflower_of_capset (by norm_num) h)).1

/-- The stronger decimal at the capset input 2.24538. -/
theorem capflower_lower_refined (h : 2.24538 ≤ Θ C3) : 1.60931028 < Θ CF :=
  lt_trans (by norm_num) (max_lt_iff.mp (capflower_of_capset (by norm_num) h)).1

/-- Combining the first rational bound with the parabolic lift removes
the need for any numerical capset estimate. -/
theorem capflower_unconditional : 1.60930480 < Θ CF := by
  have h : 2.19725 ≤ Θ C3 := by
    have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
    have e := (mul_lt_mul_of_pos_left capflower_rational
      (by norm_num : (0:ℝ) < 3)).trans_le capflower_parabola
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at e
    by_contra! ht
    have u : Θ C3 * (2866 * Θ C3 + 1) ≤ 2.19725 * (2866 * 2.19725 + 1) := by gcongr
    linarith only [e,hg,mul_le_mul_of_nonneg_left u hg.le]
  exact lt_trans (by norm_num) (max_lt_iff.mp (capflower_of_capset (by norm_num) h)).1

end Shannon
