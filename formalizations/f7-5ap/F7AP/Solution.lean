module

public import F7AP.Bounds
public import F7AP.Growth

/-!
# Five-term progression-free sets over 𝔽₇

Public theorems for comparison with the independent challenge.
-/

public section
namespace Shannon
open Filter Topology

/-- The symmetric construction with 131 blocks. -/
theorem f7_5ap_improved : 5.767241112198 < capacity P75 :=
  Five.record

/-- The strict lower bound on Θ(P₇, ₅), with an exact decimal. -/
theorem f7_5ap_record : 5.767117060902 < capacity P75 :=
  lt_trans (by norm_num) f7_5ap_improved

/-- The capacity is the ordinary exponential growth rate in the full cube. -/
theorem f7_5ap_growth :
    Tendsto (fun n : ℕ => (r75 Set.univ n : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity P75)) := by
  simpa only [Set.range_id] using! Five.growth (id : Five.K → Five.K) Five.x_pos

/-- Large progression-free sets exist in every sufficiently large dimension. -/
theorem large_f7_5ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 7), FiveAPFree s ∧
      (5.767117060902 : ℝ) ^ n < s.ncard := by
  filter_upwards [(Five.space Five.K).large (by norm_num) f7_5ap_record] with n hn
  obtain ⟨C, hC⟩ := hn
  obtain ⟨s, hs, _, he⟩ := Five.realize id C
  exact ⟨s, hs, by rw [← he]; exact hC⟩

/-- The single quartic block with three extra coordinates. -/
theorem f7_5ap_quartic :
    (7^9 - 21 * 7^5) * capacity P75 ^ 3 + 310 * 21 * 7^5 ≤ capacity P75 ^ 13 :=
  Five.Plane.quartic

/-- The strict numerical consequence of the single block. -/
theorem f7_5ap_quartic_bound : 5.76530 < capacity P75 :=
  Five.single_bound

/-- The cube-root bound with all letters required to be nonzero. -/
theorem f7_5ap_nonzero :
    (169 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ capacity P75nz :=
  Five.punctured_root

/-- The growth rate of the largest sets in the punctured cube. -/
theorem f7_5ap_nonzero_growth :
    Tendsto (fun n : ℕ => (r75 {a | a ≠ 0} n : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity P75nz)) := by
  have h : 0 < Five.punctured.val :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) Five.punctured_root
  simpa only [Subtype.range_val] using! Five.growth
    (Subtype.val : {a : Five.K // a ∈ ({a | a ≠ 0} : Set Five.K)} → Five.K) h

end Shannon
