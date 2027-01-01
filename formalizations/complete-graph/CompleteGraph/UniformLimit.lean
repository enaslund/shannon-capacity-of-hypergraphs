module

public import CompleteGraph.UniformMaximum

@[expose] public section

/-!
# The r-th roots of M₃(r) converge to the same constant

For any smaller base choose a single alphabet whose capacity exceeds
that base. At every sufficiently large r the transversal of a code
of length r gives the required r-uniform sunflower-free family.
-/

noncomputable section
namespace Shannon.Complete
open Filter Real

def uniformRate (r : ℕ) : ℝ := (M₃ r:ℝ)^((r:ℝ)⁻¹)

theorem rate_mem {r : ℕ} (hr : 0 < r) : (uniformRate r : EReal) ∈ uniformRates := by
  obtain ⟨d,ι,f,A,hA,hu,e⟩ := M₃_attained r
  refine ⟨d,r,hr,ι,f,A,hA,hu,?_⟩
  rw [e]
  rfl

theorem c₃_eq_uniform : c₃ = ⨆ r : ℕ, (uniformRate (r+1) : EReal) := by
  refine le_antisymm (sSup_le ?_) (iSup_le fun r => le_sSup (rate_mem (Nat.succ_pos r)))
  rintro x ⟨d,_|r,hr,ι,f,A,hA,hu,rfl⟩
  · exact (Nat.lt_irrefl 0 hr).elim
  apply le_iSup_of_le r
  apply EReal.coe_le_coe
  exact rpow_le_rpow (by positivity) (by exact_mod_cast le_M₃ hA hu) (by positivity)

theorem eventually_M₃ {b : ℝ} (hb : 1 ≤ b) (h : (b : EReal) < c₃) :
    ∀ᶠ r : ℕ in atTop, b^r < (M₃ r:ℝ) := by
  rw [c₃_eq,lt_iSup_iff] at h
  obtain ⟨n,hn⟩ := h
  have hc : b < k (n+1) := EReal.coe_lt_coe_iff.mp hn
  filter_upwards [eventually_large_codes hb hc] with r ⟨ι,f,w,hw,hb⟩
  obtain ⟨A,hA,hu⟩ := transversal hw
  exact hb.trans_le (by exact_mod_cast le_M₃ hA hu)

theorem tendsto_M₃ : Tendsto (fun r => (uniformRate r : EReal)) atTop (nhds c₃) := by
  apply tendsto_order.mpr
  constructor
  · intro a
    induction a using EReal.rec with
    | bot => exact fun _ => Eventually.of_forall fun _ => EReal.bot_lt_coe _
    | top => exact fun h => (not_top_lt h).elim
    | coe a =>
      intro ha
      have h : (↑(max a 1):EReal) < c₃ := by
        rcases le_total 1 a with l|u
        · rwa [max_eq_left l]
        · rw [max_eq_right u]
          simpa only [k_one] using (k_lt_c₃ 1)
      filter_upwards [eventually_gt_atTop (0:ℕ),eventually_M₃ (le_max_right _ _) h] with r hr hb
      apply EReal.coe_lt_coe
      refine (le_max_left a 1).trans_lt ?_
      rw [uniformRate,Real.lt_rpow_inv_iff_of_pos
        (zero_le_one.trans (le_max_right a 1)) (by positivity) (by exact_mod_cast hr),rpow_natCast]
      exact hb
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
    exact lt_of_le_of_lt (le_sSup (rate_mem hr)) ha

theorem limits : Tendsto (fun n => (k n : EReal)) atTop (nhds c₃) ∧
    Tendsto (fun r => (↑((M₃ r:ℝ)^((r:ℝ)⁻¹)) : EReal)) atTop (nhds c₃) :=
  ⟨tendsto_k,tendsto_M₃⟩

end Shannon.Complete
