module

public import Capflower.Triangle

@[expose] public section

/-!
# The fourth power relative to the capset capacity

Given a potential upper bound q on the ratio d, put y = 2q/(x³z).
Then x³zy = 2q. Two applications of AM–GM eliminate x and z.
All finite decimals denote rational numbers.
-/

namespace Shannon.Capflower

private lemma mean {n : ℕ} (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (ha : ∀ i, 0 < a i) (hp : t^n < ∏ i, a i) : n * t < ∑ i, a i := by
  have h := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_prod (fun i _ => (ha i).ne')] at h
  have k := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Real.log_le_sub_one_of_pos (div_pos (ha i) ht)
  simp only [Real.log_div (ha _).ne' ht.ne', Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div] at k
  rw [← lt_div_iff₀ ht]
  linarith only [h,k]

/-- Split the four terms so that each product is a constant times x³zy. -/
private lemma lower (x z y : ℝ) (hx : 0 < x) (hz : 0 < z) (hy : 0 < y)
    (hp : x^3*z*y = 2*(85/29)) :
    (85/29:ℝ)^2 + 0.065*(85/29) < 3 + 2*x + z + y + 0.065*(x+x/z) := by
  have h := mean ![0.653*x,0.653*x,0.653*x,0.86*z,0.925*y]
    (by norm_num : (0:ℝ) < 1.05362)
    (by intro i; fin_cases i <;> simp <;> positivity)
    (by
      simp [Fin.prod_univ_succ]
      linarith only [hp])
  have k := mean ![0.053*x,0.053*x,0.07*z,0.07*z,0.065*(x/z),0.075*y]
    (by norm_num : (0:ℝ) < 0.08559)
    (by intro i; fin_cases i <;> simp <;> positivity)
    (by
      simp [Fin.prod_univ_succ]
      field_simp
      linarith only [hp])
  simp [Fin.sum_univ_succ] at h k
  linarith only [h,k]

private theorem ratio_lt {x z d : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d)
    (ha : x+x/z ≤ d) (hb : 3+2*x+z+2*d/(x^3*z) ≤ d^2) : 85/29 < d := by
  by_contra! h
  let q : ℝ := 85/29
  have hq : 0 < q := by norm_num [q]
  have u : 1 ≤ q/d := (one_le_div hd).mpr h
  have b : 3+2*x+z+2*q/(x^3*z) ≤ q^2 := calc
    _ ≤ q/d * (3+2*x+z+2*d/(x^3*z)) := by
      rw [mul_add,show q/d * (2*d/(x^3*z)) = 2*q/(x^3*z) by field_simp]
      exact add_le_add_left (le_mul_of_one_le_left (by positivity) u) _
    _ ≤ q/d*d^2 := by gcongr
    _ = q*d := by field_simp
    _ ≤ q^2 := by rw [sq]; gcongr
  have k := lower x z (2*q/(x^3*z)) hx hz (by positivity) (by field_simp; norm_num [q])
  exact k.not_ge (add_le_add b (mul_le_mul_of_nonneg_left (ha.trans h) (by norm_num)))

end Shannon.Capflower

namespace Shannon
open Tensor Target Capflower
local notation "Θ" => capacity

/-- A second transfer from the capset capacity, by the triangle in the binary cube. -/
theorem capflower_power : 85 * Θ C3 < 29 * Θ CF ^ 4 := by
  obtain ⟨V⟩ := global_exists cf
  have hc := V.pos cf
  have hg := V.pos cap
  obtain ⟨z,hz,a,b⟩ := ratio V hc hg rfl (cube V)
  have h := ratio_lt hc hz (by positivity) a b
  rw [div_lt_div_iff₀ (by norm_num) hg,mul_comm _ (29:ℝ),exact_cf V] at h
  exact (mul_le_mul_of_nonneg_left (cap_le V) (by norm_num : (0:ℝ) ≤ 85)).trans_lt h

/-- The power comparison alone suffices at a capset input of 2.3. -/
theorem capflower_power_decimal (h : 2.3 ≤ Θ C3) : 1.61134 < Θ CF := by
  by_contra! e
  have a : 1 ≤ Θ CF := one_le_capacity CF_diag
  linarith only [capflower_power,h,pow_le_pow_left₀ (zero_le_one.trans a) e 4]

end Shannon
