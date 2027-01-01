module

public import Shannon

public section
namespace Shannon.TernaryCorner
open Filter Topology

private theorem source_bound : 7.7945842860320 < capacity corner :=
  lt_trans (by norm_num) record

/-- The growth rate exceeds the bound from the ordered-column construction. -/
theorem corner_record :
    ∃ X : ℝ, 7.7945842860320 < X ∧
      Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) :=
  ⟨capacity corner, source_bound, growth⟩

/-- Every sufficiently large dimension admits a corner-free set of the stated size. -/
theorem large_corner_free_sets :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)),
      CornerFree s ∧ (7.7945842860320 : ℝ)^n < s.card :=
  large_sets (by norm_num) source_bound

/-- The three-position construction gives a further improvement. -/
theorem corner_record_improved :
    ∃ X : ℝ, 7.7945850428046 < X ∧
      Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 X) :=
  ⟨capacity corner, record, growth⟩

end Shannon.TernaryCorner
