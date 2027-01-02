module

public import Corners.Integer.Forward
public import Corners.Transfer.Sums

/-! # Eliminating the fixed loss in a transferred density -/

public section
noncomputable section
namespace Corners
open Filter Topology

lemma rate_upper {P : ∀ {d : ℕ}, Torus d → ℝ → Set (ℤ × ℤ) → Prop} {c : ℝ}
    (hc : 0 < c) (h : ∀ {d : ℕ} {θ : Torus d} {A : Set (ℤ × ℤ)} {b δ : ℝ},
      0 < d → 0 < δ → δ < 1/2 → DenseRange (fun j : ℤ => j • θ) → HasDensity A b →
      0 < b → P θ δ A → ((1-2*δ)^d)^2 * (b/512) ≤ c^d) :
    ∀ l ∈ intRates @P, l ≤ c := by
  intro l hl
  rcases le_or_gt l 0 with he|hp
  · exact he.trans hc.le
  let f (δ : ℝ) := (1-2*δ)^2 * (l-δ)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have e : f 0 = l := by simp [f]
  rw [← e]
  apply le_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT (lt_min hp (by norm_num : (0:ℝ) < 1/2))] with δ hd
  obtain ⟨hδ,hd'⟩ := lt_min_iff.mp hd.2
  have hv : ∀ᶠ d in atTop, (f δ)^d ≤ 512*c^d := by
    filter_upwards [eventually_gt_atTop 0, hl.2 δ hd.1 hδ] with d hpos hA
    obtain ⟨θ,A,b,hdens,hb,hm,hs⟩ := hA
    have ht := h hpos hd.1 hd' hdens hb ((pow_pos (sub_pos.mpr hδ) d).trans_le hm) hs
    change ((1-2*δ)^2 * (l-δ))^d ≤ _
    rw [mul_pow,← pow_mul,mul_comm 2 d,pow_mul]
    linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg ((1-2*δ)^d))]
  by_contra! hn
  obtain ⟨d,h₁,h₂⟩ := (hv.and ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hc).mpr hn)).eventually (eventually_gt_atTop 512))).exists
  rw [div_pow,lt_div_iff₀ (pow_pos hc _)] at h₂
  exact h₂.not_ge h₁

theorem integer_sum : IsGreatest (intRates @IntSums) cSum := by
  refine ⟨Orbit.sum_rate,fun l hl => ?_⟩
  rw [sum_exact]
  apply rate_upper (P := @IntSums) beta_pos _ l hl
  intro d θ A b δ _ hδ hd hθ ha hb hs
  apply le_trans _ (Transfer.sum_converse hθ ha hb hs)
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀
    (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith) (by linarith)))

end Corners
