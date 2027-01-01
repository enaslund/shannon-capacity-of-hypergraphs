module

public import CompleteGraph.Families
public import CompleteGraph.Direct

@[expose] public section

/-!
# Complete, ordered and uniform formulations

The equalities include the extended value +∞. The finite-base
statements are available directly for any proposed uniform bound.
-/

noncomputable section
namespace Shannon.Complete
open Filter

/-- Without using any upper bound on the sunflower constant, the first
fixed point of the binary weighted capacity is the uniform base. Here
the infimum of the empty set is +∞. -/
theorem c₃_eq_fixed :
    c₃ = sInf ((fun t : ℝ => (t : EReal)) ''
      {t : ℝ | 1 ≤ t ∧ massCapacity S2 ![t,1] = t}) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,⟨h,e⟩,rfl⟩
    have ht := zero_le_one.trans h
    exact (fixed_iff_c₃_le ht).mp ((F_eq_mass ht).trans e)
  · generalize hc : c₃ = c
    induction c using EReal.rec with
    | bot => exact ((EReal.bot_lt_coe _).not_ge (one_le_c₃.trans_eq hc)).elim
    | top => exact le_top
    | coe t =>
      have h := EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq hc)
      exact sInf_le ⟨t,⟨h,(F_eq_mass (zero_le_one.trans h)).symm.trans (least_fixed hc).1⟩,rfl⟩

theorem binary_threshold {b : ℝ} (hb : 0 ≤ b) :
    massCapacity S2 ![b,1] = b ↔ c₃ ≤ (b : EReal) := by
  rw [← F_eq_mass hb,fixed_iff_c₃_le hb]

theorem binary_gain {b : ℝ} (hb : 0 ≤ b) :
    b < massCapacity S2 ![b,1] ↔ (b : EReal) < c₃ := by
  rw [← F_eq_mass hb]
  conv_rhs => rw [← not_le,← fixed_iff_c₃_le hb]
  exact ⟨fun h he => h.ne' he,fun h => (le_F b).lt_of_ne (Ne.symm h)⟩

theorem ordered_uniform_iff {b : ℝ} (hb : 0 ≤ b) :
    UniformBound b ↔ ∀ n : ℕ, [NeZero n] → o n ≤ b :=
  ⟨fun h n _ => (o_le_k n).trans (h.le hb n),
    fun h => uniform_of_fixed (fixed_of_iteration one_le_o ordered_step h)⟩

/-- The finite separation in extended-real notation. -/
theorem gap_extended {n : ℕ} (hn : 2 ≤ n) :
    (k n : EReal) + 1 / c₃^(n-2) ≤ c₃ := by
  generalize hc : c₃ = c
  induction c using EReal.rec with
  | bot => exact ((EReal.bot_lt_coe _).not_ge (one_le_c₃.trans_eq hc)).elim
  | top => exact le_top
  | coe b =>
    simpa only [EReal.coe_add,EReal.coe_div,EReal.coe_pow,EReal.coe_one] using
      EReal.coe_le_coe (gap hn hc)

/-- For any proved uniform upper bound b, the corresponding gap at
alphabet size n can be used without knowing the optimal value of c₃. -/
theorem gap_of_bound {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) (h : UniformBound b) :
    k n + 1 / b^(n-2) ≤ b := by
  have hu := (c₃_le_iff hb).mpr h
  have he := (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hu)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) one_le_c₃)).symm
  have ht := zero_lt_one.trans_le (EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq he))
  have hle := EReal.coe_le_coe_iff.mp (he.ge.trans hu)
  refine le_trans ?_ ((gap hn he).trans hle)
  exact add_le_add_right (one_div_le_one_div_of_le (pow_pos ht _)
    (pow_le_pow_left₀ ht.le hle _)) _

theorem tendsto_k_real {b : ℝ} (h : c₃ = (b : EReal)) : Tendsto k atTop (nhds b) :=
  EReal.tendsto_coe.mp (h ▸ tendsto_k : Tendsto (fun n => (k n : EReal)) atTop (nhds (b : EReal)))

end Shannon.Complete
