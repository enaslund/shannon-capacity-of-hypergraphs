module

public import Capflower.Polynomial
public import Shannon.CodeGrowth

@[expose] public section

/-!
# From the degree cutoff to the capacity bound

Give a subset of size k weight 2^(n−k). Their total weight is 3^n and
each low-degree monomial has weight at least 2^(n−⌊n/3⌋).
Taking arbitrary powers of a code removes the constant in the finite bound.
-/

namespace Shannon.Capflower
open Finset

private lemma count (n : ℕ) :
    ((low n).card : ℝ) * 2 ^ (n - n/3) ≤ 3 ^ n := by
  calc
    _ = ∑ _s ∈ low n, (2:ℝ) ^ (n - n/3) := by simp
    _ ≤ ∑ s ∈ low n, (2:ℝ) ^ (n - s.card) := by
      refine sum_le_sum fun s hs => pow_le_pow_right₀ (by norm_num) ?_
      have := (mem_filter.mp hs).2
      omega
    _ ≤ ∑ s ∈ (univ : Finset (Fin n)).powerset, (2:ℝ) ^ (n - s.card) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := by
      simpa [show (1:ℝ) + 2 = 3 by norm_num] using sum_pow_mul_eq_add_pow (1:ℝ) 2 (univ : Finset (Fin n))

variable {n : ℕ} {ι : Type} [Fintype ι] {w : ι → Fin n → Fin 3}

private lemma finite_bound (hw : IsCode CF w) :
    (Fintype.card ι : ℝ)^3 ≤ 8 * (27/4)^n := by
  have h : (Fintype.card ι : ℝ) ≤ 2 * (low n).card := by exact_mod_cast code_bound hw
  have h' : (Fintype.card ι : ℝ) * 2^(n-n/3) ≤ 2 * 3^n :=
    (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(n-n/3))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (count n) (by norm_num))
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((Fintype.card ι : ℝ) * 2^(n-n/3))^3 := by
      rw [mul_pow,← pow_mul,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ (2 * (3:ℝ)^n)^3 := pow_le_pow_left₀ (by positivity) h' _
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm n, pow_mul]; norm_num

theorem code_cube (hw : IsCode CF w) : (Fintype.card ι : ℝ)^3 ≤ (27/4)^n := by
  by_contra! h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt 8 ((one_lt_div (by positivity)).mpr h)
  obtain ⟨v,hv⟩ := hw.concatenate (le_refl (k*n))
  have e := finite_bound hv
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← pow_mul,mul_comm k 3,pow_mul,
    mul_comm k n,pow_mul] at e
  rw [div_pow,lt_div_iff₀ (by positivity)] at hk
  exact hk.not_ge e

end Shannon.Capflower

namespace Shannon
local notation "Θ" => capacity

/-- Equivalently, Θ(CF) ≤ 3 / 2^(2/3). -/
theorem capflower_upper : 4 * Θ CF ^ 3 ≤ 27 := by
  let b := (27/4 : ℝ) ^ ((3:ℝ)⁻¹)
  have hb : 0 ≤ b := by unfold b; positivity
  have eq : b^3 = 27/4 := by
    simpa [b] using Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ) ≤ 27/4) (by decide : 3 ≠ 0)
  have h : Θ CF ≤ b := by
    apply capacity_le hb
    intro n _ ι _ w hw
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (pow_nonneg hb _)
    rw [← pow_mul,mul_comm n,pow_mul,eq]
    exact Capflower.code_cube hw
  linarith only [eq,pow_le_pow_left₀ (zero_le_one.trans (one_le_capacity CF_diag)) h 3]

private theorem capflower_lt_two : Θ CF < 2 := by
  by_contra! h
  linarith [capflower_upper, pow_le_pow_left₀ (by norm_num) h 3]

/-- Every binary word gives a capset point, while the capflower rate is below two. -/
theorem capflower_lt_capset : Θ CF < Θ C3 := by
  obtain ⟨V⟩ := Tensor.global_exists Target.cap
  have h := Target.K_lower V 1 1 zero_le_one
  rw [Target.K, Target.ternary.eq V ⟨0,zero_lt_one⟩] at h
  have he : V.val Target.cap = Θ C3 := Target.exact_cap V
  change 2 * 1 ≤ V.val Target.cap at h
  linarith [capflower_lt_two]

/-- The polynomial bound also makes the deletion bound strict. -/
theorem capflower_lt_sunflower_add_one : Θ CF < Θ S2 + 1 := by
  have h : 1 ≤ Θ S2 := one_le_capacity (by unfold S2; decide)
  linarith [capflower_lt_two]

/-- Above Γ = 3 / 2^(1/3) the polynomial bound forces a strict parabolic comparison. -/
theorem capflower_parabola_of_large_capset (h : 729 < 4 * Θ C3 ^ 6) :
    3 * Θ CF < Θ C3 ^ 2 := by
  by_contra! he
  have e := pow_le_pow_left₀ (sq_nonneg _) he 3
  linarith only [e,h,capflower_upper]

end Shannon
