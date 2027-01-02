module

public import Petals.Estimate
public import Petals.Kraft

/-! # The first-order asymptotics -/

@[expose] public section
noncomputable section
namespace Shannon.Petals
open Real Filter Topology

theorem frac_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * (2 - fracSF k 1 1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => 1 + 1000/√k) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1000)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hK : (0:ℝ) < k := by linarith
    have h := frac_upper hk zero_le_one zero_le_one
    rw [max_eq_right (by linarith [(div_le_one hK).mpr (by linarith : (1:ℝ) ≤ k)])] at h
    linarith only [mul_le_mul_of_nonneg_left h hK.le, div_mul_cancel₀ 1 hK.ne']
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : 0 < k := by omega
    have hK : (0:ℝ) < k := by positivity
    have h := Block.fractional_lower hk
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add hK, rpow_one, ← sqrt_eq_rpow] at h
    calc
      _ ≤ (k:ℝ) * (2 - (2 - 1/k - 1000/(k*√k))) := by gcongr
      _ = _ := by field_simp; ring

theorem ordinary_limsup :
    limsup (fun k : ℕ => (k:ℝ) * (2 - thetaSF k)) atTop ≤ 1 := by
  apply le_trans _ frac_limit.limsup_eq.le
  apply limsup_le_limsup
  · exact Eventually.of_forall fun k => mul_le_mul_of_nonneg_left
      (sub_le_sub_left (frac_le_theta k) _) (Nat.cast_nonneg _)
  · exact isCoboundedUnder_le_of_le _ fun k =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (theta_le_two k))
  · exact ⟨2, frac_limit.eventually (ge_mem_nhds (by norm_num))⟩

end Shannon.Petals
