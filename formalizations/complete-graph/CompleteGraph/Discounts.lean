module

public import CompleteGraph.Cube
public import CompleteGraph.RankMoments

@[expose] public section

/-!
# The three discounts and the price budget

The two short slots have the same reference measure. The weights
already incorporate the reciprocal of the reference price. Dividing
the sum of the rank increments by T gives the dimensionless discounts cᵢ.
-/

noncomputable section
namespace Shannon.Complete.Trial.Discount
open Finset Table Rank

def L := law checked_counts

def T := 2*density (L false) + density (L true)
def D := 2*height (L false) long + height (L true) long

def c {n : ℕ} (i : Fin n) :=
  (2*increment (L false) long i + increment (L true) long i) / T

theorem density_pos (b : Bool) : 0 < density (L b) := by
  rw [L,density_eq]
  have h : 0 < U shapes b := by cases b <;> decide +kernel
  exact div_pos (Nat.cast_pos.mpr h) (mul_pos (by norm_num) scale_pos)

theorem T_pos : 0 < T := add_pos (mul_pos (by norm_num) (density_pos _)) (density_pos _)

theorem T_eq : T = (UU shapes:ℝ) / (30*scale) := by
  unfold T L UU
  rw [density_eq,density_eq]
  push_cast; ring

theorem D_eq : D = (HH shapes:ℝ) / scale := by
  unfold D L HH
  rw [height_eq,height_eq]
  push_cast; ring

theorem budget : D + T*z ≤ 3 := by
  have he : (HH shapes:ℝ)*30*10^8 + (UU shapes:ℝ)*123458313 ≤ 3*(scale:ℝ)*30*10^8 :=
    by exact_mod_cast checked_arithmetic.2.2.2.1
  rw [D_eq,T_eq,z]
  have hs := scale_pos
  field_simp
  linarith only [he]

variable {n : ℕ}

theorem c_nn (i : Fin n) : 0 ≤ c i :=
  div_nonneg (add_nonneg (mul_nonneg (by norm_num) (inc_nn _ _ _)) (inc_nn _ _ _)) T_pos.le

theorem sum_bound (n : ℕ) : (∑ i : Fin n, c i) ≤ D / T := by
  simp only [c,← sum_div,sum_add_distrib,← mul_sum]
  apply div_le_div_of_nonneg_right _ T_pos.le
  unfold D
  linarith only [inc_bound (L false) long n,inc_bound (L true) long n]

def millionths (j : Fin 3) : ℕ := ![1000000,808176,409142] j

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
theorem discounts : ∀ j, millionths j * UU shapes * 30^2 ≤ totalScore shapes j * 10^6 := by
  decide +kernel

theorem first_three (hn : 3 ≤ n) (j : Fin 3) :
    (millionths j:ℝ)/10^6 ≤ c (ix hn j) := by
  rw [c,le_div_iff₀ T_pos]
  have h : (millionths j:ℝ) * UU shapes * 30^2 ≤ (totalScore shapes j:ℝ) * 10^6 :=
    by exact_mod_cast discounts j
  have a : (millionths j:ℝ) / 10^6 * T ≤ (totalScore shapes j:ℝ) / ((scale:ℝ)*30^3) := by
    rw [T_eq]
    have hs := scale_pos
    field_simp
    linarith only [h]
  unfold totalScore at a
  push_cast at a
  rw [add_div, mul_div_assoc 2] at a
  unfold L
  linarith only [a,score_le checked_counts hn false j,score_le checked_counts hn true j]

end Shannon.Complete.Trial.Discount
