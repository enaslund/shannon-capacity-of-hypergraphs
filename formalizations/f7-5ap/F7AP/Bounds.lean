module

public import F7AP.Lift
public import F7AP.Plane

/-!
# Numerical consequences

All decimals are exact rationals in ℝ. For the lift use 131 blocks,
rounding the two positive factors down before exponentiation.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five

theorem punctured_root : (169 : ℝ) ^ ((3 : ℝ)⁻¹) ≤ punctured.val := by
  apply le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide) punctured.nonneg
  have h := Real.rpow_inv_natCast_pow (x := 169) (n := 3) (by norm_num) (by decide)
  simpa only [Nat.cast_ofNat] using h.le.trans punctured_cube

private theorem ratio {m y : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ 7^9 - m * 7^5) (h : x ≤ y) :
    gain m y / y^13 ≤ gain m x / x^13 := by
  have hx := x_pos
  have decomp (z : ℝ) (hz : 0 < z) :
      gain m z / z^13 = (7^9 - m * 7^5) / z^10 + 310*m*7^5 / z^13 := by
    unfold gain
    field_simp
  rw [decomp _ (hx.trans_le h), decomp _ hx]
  exact add_le_add (div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ hx.le h _))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hx.le h _))

theorem single_bound : 5.76530 < x := by
  have hx := x_pos
  by_contra! h
  have h₁ : 1 < gain 21 5.76530 / 5.76530^13 := by norm_num [gain]
  exact h₁.not_ge ((ratio (by norm_num) (by norm_num) h).trans
    ((div_le_one (by positivity)).mpr Plane.quartic))

private def R : ℝ := 5.767241112198
private def t : ℝ := 5.528774813678
private def a : ℝ := 0.999684808896

private theorem margin : R < t * a^131 + Zero.mass 131 / R^6 := by
  norm_num [R, t, a, Zero.mass]

theorem record : 5.767241112198 < x := by
  have hx := x_pos
  change R < x
  by_contra! h
  have ht : t ≤ punctured.val :=
    le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide) punctured.nonneg
      (le_trans (by norm_num [t] : t^3 ≤ 169) punctured_cube)
  have ha : a ≤ gain 33 x / x^13 :=
    (show a ≤ gain 33 R / R^13 by norm_num [R, a, gain]).trans
      (ratio (by norm_num) (by norm_num) h)
  have hm : 0 ≤ Zero.mass 131 := by norm_num [Zero.mass]
  refine margin.not_ge (le_trans ?_ ((Lift.bound (k := 131) (by decide)).trans h))
  exact add_le_add
    (mul_le_mul ht (pow_le_pow_left₀ (by norm_num [a]) ha 131)
      (by norm_num [a]) punctured.nonneg)
    (div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ hx.le h 6))

end Shannon.Five
