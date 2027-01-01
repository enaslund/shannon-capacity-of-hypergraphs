module

public import CompleteGraph.UniformLimit

@[expose] public section

/-!
# Using a finite bound for the sunflower constant

The limit statements in the extended reals are unconditional. Given
any exponential upper bound for uniform families, we identify all
three real limits, the least possible bound and the first fixed point.
-/

noncomputable section
namespace Shannon.Complete
open Filter

theorem real_limits {b : ℝ} (hb : 0 ≤ b) (h : UniformBound b) :
    ∃ c : ℝ, c₃ = (c : EReal) ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ UniformBound t} c ∧
      IsLeast {t : ℝ | 1 ≤ t ∧ massCapacity S2 ![t,1] = t} c ∧
      Tendsto k atTop (nhds c) ∧ Tendsto o atTop (nhds c) ∧
      Tendsto uniformRate atTop (nhds c) ∧
      ∀ n : ℕ, 2 ≤ n → k n + 1 / c^(n-2) ≤ c := by
  have hu := (c₃_le_iff hb).mpr h
  have he := (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hu)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) one_le_c₃)).symm
  have hc := EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq he)
  have hp := zero_le_one.trans hc
  refine ⟨_,he,⟨⟨hp,(c₃_le_iff hp).mp he.le⟩,?_⟩,
    ⟨⟨hc,(binary_threshold hp).mpr he.le⟩,?_⟩,tendsto_k_real he,?_,?_,fun _ hn => gap hn he⟩
  · rintro t ⟨ht,hw⟩
    exact EReal.coe_le_coe_iff.mp (he.ge.trans ((c₃_le_iff ht).mpr hw))
  · rintro t ⟨ht,hw⟩
    exact EReal.coe_le_coe_iff.mp (he.ge.trans ((binary_threshold (zero_le_one.trans ht)).mp hw))
  · exact EReal.tendsto_coe.mp (he ▸ tendsto_o :
      Tendsto (fun n => (o n : EReal)) atTop (nhds (↑c₃.toReal : EReal)))
  · exact EReal.tendsto_coe.mp (he ▸ tendsto_M₃ :
      Tendsto (fun r => (uniformRate r : EReal)) atTop (nhds (↑c₃.toReal : EReal)))

end Shannon.Complete
