module

public import Corners.Beta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing a dimension for the Behrend bound -/

@[expose] public section
noncomputable section
namespace Corners.Behrend
open Real

def root (N : ℝ) := √(logb 2 N)
def rate (a : ℝ) := √(2 * logb 2 (1/a))

variable {N a b ε : ℝ} {n d : ℕ}

lemma rate_pos (ha : 0 < a) (hu : a < 1) : 0 < rate a :=
  sqrt_pos_of_pos (mul_pos two_pos (logb_pos (by norm_num) ((one_lt_div ha).mpr hu)))

lemma root_pos (hn : 1 < N) : 0 < root N := sqrt_pos_of_pos (logb_pos (by norm_num) hn)

lemma multiple (hd : 0 < d) (hb : 0 < b) (hn : 1 < N) :
    ∃ k : ℕ, 2 ≤ k ∧ 2*root N/b ≤ (↑(k*d):ℝ) ∧ (↑(k*d):ℝ) ≤ 2*root N/b + 2*d := by
  let t := 2*root N/b
  have h := root_pos hn
  have hp : 0 < t/(d:ℝ) := by unfold t; positivity
  let k := ⌈t/d⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr hp
  have h₁ : t ≤ k*(d:ℝ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₂ : k*(d:ℝ) < t+d := by
    have h := Nat.ceil_lt_add_one hp.le
    rw [← sub_lt_iff_lt_add] at h
    linarith [(lt_div_iff₀ (by positivity : 0 < (d:ℝ))).mp h]
  refine ⟨k+1,by omega,?_⟩
  push_cast
  change t ≤ _ ∧ _ ≤ t + _
  constructor <;> linarith

lemma price (hn : 1 < N) (hb : 0 < b) (h : 2*root N/b ≤ n) :
    N^(2/(n:ℝ)) ≤ (2:ℝ)^(b * root N) := by
  have hp := root_pos hn
  have u : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h
  have e := sq_sqrt (logb_pos (by norm_num : (1:ℝ) < 2) hn).le
  change root N ^ 2 = logb 2 N at e
  calc
    _ = (2:ℝ)^(logb 2 N * (2/n)) := by
      rw [rpow_mul (by norm_num),rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      rw [← e,← mul_div_assoc,div_le_iff₀ u]
      nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mp h) hp.le]

lemma retention (ha : 0 < a) (hu : a < 1) (h : (n:ℝ) ≤ 2*root N/rate a + 2*d) :
    a^(2*d) / (2:ℝ)^(rate a * root N) ≤ a^n := by
  have hb := rate_pos ha hu
  have he : rate a ^ 2 = 2 * logb 2 (1/a) :=
    sq_sqrt (mul_nonneg (by norm_num) (logb_nonneg (by norm_num) ((one_le_div ha).mpr hu.le)))
  have hl : logb 2 a = -(rate a ^ 2 / 2) := by rw [one_div,logb_inv] at he; linarith
  have hz (m : ℕ) : a^m = (2:ℝ)^(logb 2 a * m) := by
    rw [rpow_mul (by norm_num),rpow_natCast,rpow_logb (by norm_num) (by norm_num) ha]
  rw [hz,hz,← rpow_sub (by norm_num),hl]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have k := mul_le_mul_of_nonneg_left h (sq_nonneg (rate a))
  field_simp at k
  nlinarith only [mul_le_mul_of_nonneg_left k hb.le,k]

lemma dimension (hb : 0 < b) (hn : 1 < N) (he : 0 < ε) (h : (n:ℝ) ≤ 2*root N/b + 2*d) :
    (n:ℝ) ≤ (2/(ε * log 2 * b) + 2*d) * (2:ℝ)^(ε * root N) := by
  have hp := root_pos hn
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hu : log 2 * (ε * root N) ≤ (2:ℝ)^(ε * root N) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact le_trans (by linarith) (Real.add_one_le_exp _)
  refine h.trans ?_
  rw [add_mul]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
    exact le_of_eq (by field_simp)
  · exact le_mul_of_one_le_right (by positivity) (one_le_rpow (by norm_num) (by positivity))

end Corners.Behrend
