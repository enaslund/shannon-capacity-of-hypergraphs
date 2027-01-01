module

public import Shannon.Majorant

@[expose] public section

/-!
# Moments on a triangular array

Row i has i points, for i from 1 to N. Use the coordinates
x = 2i/N - 1 and y = 2j/i - 1. A telescoping power difference
bounds the error in each row. Thus the limiting moments separate
into those of a uniform variable y and a variable x with weight 1+x.
-/

namespace Shannon.TernaryCorner
namespace Mesh
open Finset Tiles
noncomputable section

def moment (k : ℕ) : ℝ := (1 - (-1:ℝ)^(k+1)) / (2 * (k+1))
def node (N i : ℕ) : ℝ := 2*i / N - 1
def endpt {N : ℕ} (i : Fin N) := node N (i.val+1)
def point {N} (x : Grid N) : Point := (endpt x.1, endpt x.2)

theorem abs_moment (k) : |moment k| ≤ 1 := by
  rw [moment,abs_div,abs_of_pos (show 0 < 2*((k:ℝ)+1) by positivity),
    div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  rw [abs_pow,abs_neg,abs_one,one_pow]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem unit {N i : ℕ} (h : 0 < N) (hi : i ≤ N) : |node N i| ≤ 1 := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast h
  have hs : (i : ℝ) ≤ N := by exact_mod_cast hi
  rw [node,abs_le]
  constructor
  · linarith [show (0 : ℝ) ≤ 2*i / N by positivity]
  · have : 2*(i:ℝ)/N ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith

theorem endpt_unit {N : ℕ} (i : Fin N) : |endpt i| ≤ 1 := unit (Nat.zero_lt_of_lt i.isLt) i.isLt

private def geom (x y : ℝ) (k : ℕ) :=
  ∑ i ∈ range (k+1), x^i * y^(k-i)

private theorem line (x y : ℝ) (k : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |((k:ℝ)+1)*x^k - geom x y k| ≤ (k+1:ℝ) * (|x-y| * k) := by
  rw [show ((k:ℝ)+1)*x^k = ∑ _ ∈ range (k+1), x^k by simp,geom,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range (k+1), |x-y| * k := by
      apply sum_le_sum
      intro i hi
      have l := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show x^k - x^i*y^(k-i) = x^i * (x^(k-i)-y^(k-i)) from by
        rw [mul_sub,← pow_add,Nat.add_sub_of_le l],abs_mul,abs_pow]
      apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans
      apply (abs_pow_sub_pow_le _ _ _).trans
      apply (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy))).trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le k i) (abs_nonneg _)
    _ = _ := by simp

theorem row {N : ℕ} (hn : 0 < N) (k : ℕ) :
    |(∑ i : Fin N, endpt i ^ k) - N * moment k| ≤ 2 * (k : ℝ) := by
  let G (i : ℕ) := geom (node N (i+1)) (node N i) k
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have diff (i) : node N (i+1) - node N i = 2 / N := by
    simp only [node,Nat.cast_add,Nat.cast_one]
    ring
  have sumG : ∑ i ∈ range N, G i = ((k:ℝ) + 1) * (N * moment k) := by
    apply mul_right_cancel₀ (show (2:ℝ)/N ≠ 0 by positivity)
    calc
      _ = ∑ i ∈ range N, (node N (i+1) ^ (k+1) - node N i ^ (k+1)) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← diff i]
        simpa only [G,geom,Nat.add_sub_cancel] using
          geom_sum₂_mul (node N (i+1)) (node N i) (k+1)
      _ = node N N ^ (k+1) - node N 0 ^ (k+1) := sum_range_sub (fun i => node N i ^ (k+1)) N
      _ = _ := by
        rw [show node N N = 1 by unfold node; field_simp; ring,
          show node N 0 = -1 by simp [node], one_pow,moment]
        field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
  rw [← abs_of_pos (show (0:ℝ) < k+1 by positivity), ← abs_mul, abs_of_pos
    (show (0:ℝ) < k+1 by positivity), mul_sub,← sumG, mul_sum]
  unfold endpt
  rw [Fin.sum_univ_eq_sum_range (fun i => ((k:ℝ)+1) * (node N (i+1))^k),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ range N, ((k:ℝ)+1) * (2/N * k) := by
      refine sum_le_sum fun i hi => ?_
      have l := mem_range.mp hi
      have e := line _ _ k (unit hn (show i+1 ≤ N from l)) (unit hn (le_of_lt l))
      rwa [diff i,abs_of_pos (by positivity : (0:ℝ)<2/N)] at e
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

theorem exponent (i : ℕ) : (i : ℝ) + 1 ≤ 2 * ρ^i := by
  have h : 1 + (i:ℝ)*(1/2) ≤ ρ^i := by
    simpa [ρ,show (3:ℝ)/2 = 1 + 1/2 by norm_num] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) i
  linarith

/-- A weighted finite sum as a linear functional. -/
def rule {I : Type} [Fintype I] (w : I → ℝ) (p : I → Point) : Test where
  toFun f := ∑ i, w i * f (p i)
  map_add' u v := by simp [mul_add,sum_add_distrib]
  map_smul' c u := by simp [mul_sum,mul_left_comm]

def array (N : ℕ) : Test := rule (fun _ : Grid N => 2 / (N:ℝ)^2) point

private theorem outer {N : ℕ} (hn : 0 < N) (i) :
    |(∑ a : Fin N, (2/(N:ℝ)^2) * (endpt a^i * (a.val+1 : ℕ))) -
      (moment i + moment (i+1))| ≤ (4*(i:ℝ)+2) / N := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  have e (a : Fin N) :
      (2/(N:ℝ)^2) * (endpt a^i * (a.val+1 : ℕ)) = (endpt a^i + endpt a^(i+1)) * (N:ℝ)⁻¹ := by
    rw [pow_succ (endpt a), ← mul_one_add]
    unfold endpt node
    field_simp
    ring
  simp_rw [e]
  rw [← sum_mul,sum_add_distrib]
  let d (k) := (∑ a : Fin N, endpt a ^ k) - N * moment k
  rw [show ((∑ a : Fin N, endpt a^i)+(∑ a : Fin N, endpt a^(i+1))) * (N:ℝ)⁻¹ -
      (moment i + moment (i+1)) = (d i + d (i+1)) / N from by unfold d; field_simp; ring,
    abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (abs_add_le _ _).trans
  simpa [d,show 2*(i:ℝ) + 2*((i:ℝ)+1) = 4*i+2 by ring] using
    add_le_add (row hn i) (row hn (i+1))

theorem area {N : ℕ} (hn : 0 < N) (i j : ℕ) :
    |array N (power i j) - (moment i + moment (i+1))*moment j| ≤
      8/(N:ℝ) * ρ^(i+j) := by
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  let z (a : Fin N) := 2/(N:ℝ)^2 * (endpt a^i * (a.val+1 : ℕ))
  have d (a : Fin N) : |(∑ b : Fin (a.val+1), 2/(N:ℝ)^2 *
      (endpt a^i * endpt b^j)) - z a * moment j| ≤ 2/(N:ℝ)^2 * (2*j) := by
    rw [← mul_sum,← mul_sum]
    unfold z
    rw [mul_assoc,mul_assoc, ← mul_sub, ← mul_sub,abs_mul,abs_mul,abs_pow,
      abs_of_pos (by positivity : (0:ℝ) < 2/(N:ℝ)^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (endpt_unit a))).trans
      (row (Nat.succ_pos _) j)
  have h : |array N (power i j) - (∑ a, z a) * moment j| ≤ 4*j/(N:ℝ) := by
    change |(∑ a : Grid N, 2/(N:ℝ)^2 * power i j (point a)) - _| ≤ _
    rw [Fintype.sum_sigma,sum_mul,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun a _ => d a)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    field_simp
    ring
  have t := outer hn i
  have v : |(∑ a, z a) * moment j - (moment i + moment (i+1))*moment j| ≤
      (4*(i:ℝ)+2)/N := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_moment _)).trans t
  apply (abs_sub_le _ _ _).trans ((add_le_add h v).trans _)
  rw [← add_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  have e := exponent (i+j)
  push_cast at e
  linarith

end
end Mesh
end Shannon.TernaryCorner
