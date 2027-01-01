module

public import Z4ThreeTerm

public section
namespace Z4ThreeTerm
open Filter Topology

/-- The n-th roots of the maximum sizes converge to T. -/
theorem rate_tendsto :
    Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 T) :=
  growth_limit

/-- Four simultaneous quotient recursions give this strict lower bound. -/
theorem quotient_bound : 3.027886516939529631716935613535 < T :=
  threshold.trans_le Rec.Numbers.target.le_T

/-- Every sufficiently large dimension admits a set exceeding this bound. -/
theorem large_sets :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ZMod 4),
      Free s ∧ (3.027886516939529631716935613535 : ℝ) ^ n < s.card :=
  Rec.Numbers.target.eventual (by norm_num) threshold

/-- Each block of eight coordinates contributes a factor of 6980, up to a
linear loss in the number of blocks. Any remaining coordinates may be fixed. -/
theorem eight_blocks (m n : ℕ) (h : 8 * m ≤ n) : 6980 ^ m ≤ (118 * m + 1) * r n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mul_comm 118, mul_comm 8]
  refine (Ordered.count m).trans (Nat.mul_le_mul_left _ (le_trans ?_ (supermultiplicative _ _)))
  exact Nat.le_mul_of_pos_right _ (Nat.cast_pos.mp (r_pos k))

/-- The rate obtained from the eight-coordinate construction. -/
theorem ordered_bound :
    3.02330475 < (6980 : ℝ) ^ (1 / 8 : ℝ) ∧ (6980 : ℝ) ^ (1 / 8 : ℝ) ≤ T := by
  have e : ((6980 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 6980 := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (n := 8) (by norm_num) (by decide)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 8 (by positivity)
    rw [e]
    norm_num
  · exact le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) T_pos.le (e.trans_le Ordered.rate)

/-- A single rank sum gives more than 1.23 times 82^384 points in dimension 1536. -/
theorem finite_bound : 123 * 82 ^ 384 < 100 * r 1536 :=
  Ordered.finite

end Z4ThreeTerm
