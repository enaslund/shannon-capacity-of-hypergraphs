module

public import CompleteGraph.Basic

@[expose] public section

/-!
# A uniform affine majorant for the logarithmic estimate

Use the tangent of z exp(−z) at q. It lies below the function on
z ≥ 2 and q ≥ 4. To the left of q use a quadratic lower bound on exp.
To the right square the linear bound for exp((q−z)/2).
One log comparison then suffices for the entire infinite range.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Explicit
open Real

lemma tangent {z q : ℝ} (hz : 2 ≤ z) (hq : 4 ≤ q) :
    q^2 - (q-1)*z ≤ z * exp (q-z) := by
  have hz' : 0 ≤ z := by linarith only [hz]
  by_cases h₀ : z ≤ q
  · have e := Real.sum_le_exp_of_nonneg (sub_nonneg.mpr h₀) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e hz')
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (q-z))]
  have h₄ : 4 ≤ z := by linarith only [hq,h₀]
  by_cases h : 0 ≤ (q-z)/2 + 1
  · have h₁ := pow_le_pow_left₀ h (add_one_le_exp _) 2
    rw [← exp_nat_mul, show ((2:ℕ):ℝ)*((q-z)/2) = q-z by push_cast; ring] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hz')
    linarith only [mul_nonneg (sub_nonneg.mpr h₄) (sq_nonneg (q-z))]
  · refine le_trans ?_ (mul_nonneg hz' (exp_pos _).le)
    linarith only [hq,mul_nonneg (show 0 ≤ q-1 by linarith only [hq])
      (show 0 ≤ z-q-2 by linarith only [h])]

lemma majorant {D B C c m q : ℝ} (hm : 0 < m) (hz : 2 ≤ log m - c)
    (hd : 0 < D) (hq : 4 ≤ q) (hb : B*(q-1) ≤ D*q^2)
    (hc : D*exp (q+c) ≤ C*(q-1)) :
    m * (B/(log m - c)) ≤ D*m+C := by
  let z := log m - c
  have hp : 0 < q-1 := by linarith only [hq]
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have e : m * (z*exp (q-z)) = z * exp (q+c) := by
    rw [mul_left_comm,← exp_log hm,← exp_add]
    have eq : log m + (q-z) = q+c := by unfold z; ring
    rw [eq]
  have t := mul_le_mul_of_nonneg_left (tangent hz hq) hm.le
  change m * (q^2-(q-1)*z) ≤ m*(z*exp (q-z)) at t
  rw [e] at t
  rw [← mul_div_assoc,div_le_iff₀ hz']
  apply le_of_mul_le_mul_right _ hp
  change _ ≤ (D*m+C)*z*(q-1)
  linarith only [mul_le_mul_of_nonneg_left hb hm.le,mul_le_mul_of_nonneg_left t hd.le,
    mul_le_mul_of_nonneg_left hc hz'.le]

theorem affine {L I A B c r q : ℝ} {n : ℕ}
    (h : k n ^ 3 < ((n:ℝ)-r)*(A+B/(log ((n:ℝ)-r)-c)))
    (hm : 0 < (n:ℝ)-r) (hz : 2 ≤ log ((n:ℝ)-r)-c)
    (hd : A < L) (hq : 4 ≤ q) (hb : B*(q-1) ≤ (L-A)*q^2)
    (hc : (L-A)*exp (q+c) ≤ (L*r-I)*(q-1)) :
    k n ^ 3 < L*(n:ℝ)-I := by
  linarith only [h,majorant hm hz (sub_pos.mpr hd) hq hb hc]

end Shannon.Complete.Trial.Table.Explicit
