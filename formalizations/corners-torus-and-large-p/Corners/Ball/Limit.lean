module

public import Corners.Upper
public import Corners.Ball.Grid

/-! # The sharp sum-lifting rate -/

public section
namespace Corners
open MeasureTheory Filter Topology Real

lemma common_le (d : ℕ) : v₀ d ≤ v d :=
  (best_spec (empty_common d)).mpr fun S hS hs =>
    (best_spec (empty_common d).sums).mp le_rfl S hS hs.sums

lemma common_ball (d : ℕ) (hd : 2 ≤ d) : ballRatio d / 256 ≤ v₀ d := by
  obtain ⟨S,_,_,hS,hs,h,_⟩ := geometric hd (fun _ : Unit => (0 : Torus d))
    (by simp) (le_refl 1) (by simp)
  exact h.trans ((best_spec (empty_common d)).mp le_rfl _ hS hs)

lemma common_lower (d : ℕ) (hd : 2 ≤ d) :
    beta^d / (1024*√(d:ℝ)) ≤ v₀ d := by
  apply le_trans _ (common_ball d hd)
  apply le_trans _ (div_le_div_of_nonneg_right (Ball.ratio_bounds hd).1 (by norm_num : (0:ℝ) ≤ 256))
  exact le_of_eq (by ring)

lemma sum_limit {f : ℕ → ℝ} (hl : ∀ d, v₀ d ≤ f d) (hu : ∀ d, f d ≤ v d) :
    Tendsto (fun d : ℕ => f d ^ (d⁻¹:ℝ)) atTop (𝓝 beta) := by
  have hn (d) := (v₀_bounds d).1.trans (hl d)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx beta_pos)
    obtain ⟨hxy,hy⟩ := max_lt_iff.mp hy
    have e := tendsto_pow_const_div_const_pow_of_one_lt 1 ((one_lt_div hy).mpr hy')
    filter_upwards [eventually_ge_atTop 2,e.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1024))] with d hd h
    have hd' : 0 < d := by omega
    have b := beta_pos
    change (d:ℝ)^1/(beta/y)^d < 1/1024 at h
    rw [pow_one,div_pow] at h
    field_simp at h
    apply hxy.trans
    apply lt_of_not_ge
    intro he
    have t := pow_le_pow_left₀ (Real.rpow_nonneg (hn d) _) he d
    rw [rpow_inv_natCast_pow (hn d) hd'.ne'] at t
    have k := ((common_lower d hd).trans (hl d)).trans t
    rw [div_le_iff₀ (by positivity)] at k
    have m : √(d:ℝ) ≤ (d:ℝ) := by
      rw [sqrt_le_iff]
      have hd'' : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
      constructor <;> nlinarith
    nlinarith [mul_le_mul_of_nonneg_left m (pow_nonneg hy.le d)]
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with d hd
    apply lt_of_le_of_lt _ hx
    apply le_of_pow_le_pow_left₀ hd.ne' beta_pos.le
    rw [rpow_inv_natCast_pow (hn d) hd.ne']
    exact (hu d).trans (v_upper d)

theorem sum_exact : cSum = beta := by
  refine le_antisymm sum_upper (le_of_tendsto (sum_limit common_le (fun _ => le_rfl)) ?_)
  filter_upwards [eventually_gt_atTop 0] with d hd
  refine le_csSup ?_ ⟨d,hd,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨n,_,rfl⟩
  exact Real.rpow_le_one (v_bounds n).1 (v_bounds n).2 (by positivity)

end Corners
