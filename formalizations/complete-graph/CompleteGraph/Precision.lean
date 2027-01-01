module

public import CompleteGraph.Cube
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-!
# Reporting the finite cube-root bound

Keep both parameters of the certificate before rounding. Compute strict
upper endpoints in units of 10⁻¹⁵ by an integer cube root.
-/

namespace Shannon.Complete

theorem cube_refined {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 ≤ 42.106768139 * ((n:ℝ) - 2.4691662611) := by
  open Trial.Table in
    have h := Trial.Table.bound Trial.Table.verified hn
    rw [price, div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ z_pos.ne'] at h
    exact h

def scaledCube (n : ℕ) : ℕ := 42106768139 * 10^36 * n - 42106768139 * 24691662611 * 10^26

def cubeDigits (n : ℕ) : ℕ := Nat.nthRoot 3 (scaledCube n) + 1

private theorem of_digits {n y : ℕ} (hn : 4 ≤ n) (e : scaledCube n < y ^ 3) :
    k n < (y:ℝ)/10^15 := by
  have b : 42106768139 * 24691662611 * 10^26 ≤ 42106768139 * 10^36 * n :=
    (by decide : 42106768139 * 24691662611 * 10^26 ≤ (42106768139:ℕ)*10^36*4).trans
      (Nat.mul_le_mul_left _ hn)
  have h : 42106768139 * 10^36 * (n:ℝ) < (y:ℝ)^3 + 42106768139 * 24691662611 * 10^26 := by
    exact_mod_cast (Nat.sub_lt_iff_lt_add b).mp e
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  linarith only [cube_refined hn,h]

theorem cube_rounded {n : ℕ} (hn : 4 ≤ n) : k n < (cubeDigits n:ℝ)/10^15 :=
  of_digits hn (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (scaledCube n))

end Shannon.Complete
