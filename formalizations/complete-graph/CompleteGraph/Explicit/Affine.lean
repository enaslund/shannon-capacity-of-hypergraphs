module

public import CompleteGraph.Explicit.Log
public import CompleteGraph.Explicit.Tangent
public import CompleteGraph.Precision

@[expose] public section

/-!
# Checking one rational tangent

Below 20 letters fall back on the equal-price estimate. Above that
point we can use z ≥ 2 in the tangent inequality.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Explicit
open Real

theorem line {L I A B c r : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (h : k n ^ 3 < ((n:ℝ)-r)*(A+B/(log ((n:ℝ)-r)-c)))
    (q : ℝ) (t : ℕ) (hr : r ≤ 2.5) (hc : c ≤ 0.4)
    (hL : 41.98 ≤ L) (hi : I ≤ 100.8)
    (ha : A < L) (hq : 4 ≤ q) (hb : B*(q-1) ≤ (L-A)*q^2)
    (ht : 0 < t) (he : q+c ≤ log t) (hg : (L-A)*t ≤ (L*r-I)*(q-1)) :
    k n ^ 3 < L*(n:ℝ)-I := by
  by_cases hsmall : n ≤ 20
  · have a : (n:ℝ) ≤ 20 := by exact_mod_cast hsmall
    linarith only [cube_refined hn,a,hi,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg n)]
  have hlarge : (20:ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  have e := LogBounds.lower 15 1 2700000000000000 (by decide +kernel)
  norm_num at e
  have z := log_le_log (by norm_num : (0:ℝ) < 15)
    (show 15 ≤ (n:ℝ)-r by linarith only [hlarge,hr])
  have hz : 2 ≤ log ((n:ℝ)-r)-c := by linarith only [z,e,hc]
  apply affine h (by linarith only [hr,hlarge]) hz ha hq hb
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (sub_nonneg.mpr ha.le))
    (by rw [exp_log (Nat.cast_pos.mpr ht)]; exact hg)

end Shannon.Complete.Trial.Table.Explicit
