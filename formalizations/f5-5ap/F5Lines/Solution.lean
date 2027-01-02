module

public import F5Lines.Cycle
public import F5Lines.Lift
public import F5Lines.Growth

public section
namespace Shannon
open Filter Topology

/-- A strict lower bound for the five-row zero-sum relation. -/
theorem f5_zero_sum_record :
    2.208299673146382193638823438372424544225565078 < capacity Z := by
  refine lt_of_eq_of_lt ?_ Lines.Cert.lower
  norm_num [Lines.Cert.target, Lines.Cert.targetN, Lines.Cert.S]

/-- A six-coordinate lift from zero-sum codes to line-free codes. -/
theorem f5_5ap_lift :
    5^5 * capacity Z ≤ capacity P55 ^ 6 :=
  Lines.Lift.lower

/-- The strict lower bound for Θ(P₅,₅). -/
theorem f5_5ap_record :
    4.363329446614093268789174094845 < capacity P55 := by
  have hn : 0 ≤ capacity P55 := by
    obtain ⟨V, h⟩ := Lines.attain Lines.pdiag
    rw [← h]
    exact V.nn _
  by_contra! h
  have hu := pow_le_pow_left₀ hn h 6
  have hc := f5_5ap_lift.trans hu
  linarith only [hc, f5_zero_sum_record]

/-- The nth root of the maximum line-free set size tends to Θ(P₅,₅). -/
theorem f5_5ap_growth :
    Tendsto (fun n => (lineFreeNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity P55)) :=
  Lines.growth (lt_trans (by norm_num) f5_5ap_record)

/-- Line-free sets beating the stated base in all sufficiently large dimensions. -/
theorem large_f5_5ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), LineFree s ∧
      (4.363329446614093268789174094845 : ℝ)^n < s.ncard :=
  Lines.large (by norm_num) f5_5ap_record

end Shannon
