module

public import F5Four.Record

/-! # Four-term arithmetic progression-free sets in 𝔽₅ⁿ -/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- The strict lower bound for the Shannon capacity of four-term progressions. -/
theorem f5_4ap_record :
    3.8487917777767849051269231725 < theta54 := Four.record

/-- The supremum is also the limit of the nth roots of the maxima. -/
theorem f5_4ap_growth :
    Tendsto (fun n : ℕ => (r4 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 theta54) := Four.growth

/-- Sets beating the stated exponential bound in every sufficiently large dimension. -/
theorem large_f5_4ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), FourAPFree s ∧
      (3.8487917777767849051269231725 : ℝ) ^ n < s.ncard := Four.large (by norm_num) f5_4ap_record

/-- The six-dimensional construction of Führer and Taranchuk. -/
theorem f5_4ap_norm_graph :
    FourAPFree normGraph ∧ normGraph.ncard = 3125 := Four.graph

/-- The product bound, including r₄(6) ≥ 3125. -/
theorem f5_4ap_norm_powers (m : ℕ) : 3125^m ≤ r4 (6*m) := Four.graph_powers m

/-- The norm graph alone gives the benchmark rate and its strict decimal lower bound. -/
theorem f5_4ap_norm_bound :
    3.82362245665865006928133242542674692994516935672594 < (5 : ℝ) ^ (5/6 : ℝ) ∧
    (5 : ℝ) ^ (5/6 : ℝ) ≤ theta54 := Four.benchmark

/-- The decimal in the new bound strictly improves the norm graph rate. -/
theorem f5_4ap_improvement :
    (5 : ℝ) ^ (5/6 : ℝ) < 3.8487917777767849051269231725 := Four.improvement

end Shannon
