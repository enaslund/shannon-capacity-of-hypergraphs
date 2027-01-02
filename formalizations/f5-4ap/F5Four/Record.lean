module

public import F5Four.Convex
public import F5Four.Evaluate

/-! # Integer enclosures and the strict capacity bound -/

@[expose] public section
noncomputable section
namespace Shannon.Four
namespace Cert

abbrev Within (v : Box) (l u : ℕ) : Prop :=
  l * denom^5 ≤ v.lo * 10000 ∧ v.hi * 10000 ≤ u * denom^5

theorem range (q : Node) {l u : ℕ} (h : Within (evaluate q) l u) :
    (l : ℝ)/10000 ≤ score q.p ∧ score q.p ≤ (u : ℝ)/10000 := by
  obtain ⟨a, b⟩ := evaluate_spec q
  have v : 0 < (denom : ℝ)^5 := pow_pos denom_pos _
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ v
    rw [mul_right_comm (score q.p)]
    exact le_trans (by exact_mod_cast h.1 : (l : ℝ) * denom^5 ≤ (evaluate q).lo * (10000 : ℝ))
      (mul_le_mul_of_nonneg_right a (by norm_num))
  · rw [le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ v
    rw [mul_right_comm (score q.p)]
    exact (mul_le_mul_of_nonneg_right b (by norm_num : (0 : ℝ) ≤ 10000)).trans
      (by exact_mod_cast h.2)

end Cert

open Cert

-- Compute one point at a time to bound peak memory.
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem left_check : Within (evaluate leftPoint) 974855 974857 := by decide +kernel
private theorem center_check : Within (evaluate centerPoint) 974851 974853 := by decide +kernel
private theorem right_check : Within (evaluate rightPoint) 974858 974860 := by decide +kernel

theorem record : 3.8487917777767849051269231725 < theta54 := by
  by_contra! h
  have hp := positive_price (h.trans_lt (by norm_num))
  have t : 97.484 < score price := by
    refine by_secants ?_ ?_ ?_ price hp
    · convert range leftPoint left_check using 2 <;> norm_num [leftPoint, Node.p]
    · convert range centerPoint center_check using 2 <;> norm_num [centerPoint, Node.p]
    · convert range rightPoint right_check using 2 <;> norm_num [rightPoint, Node.p]
  have g := score_bound hp Cert.budget_ok
  have q := pow_le_pow_left₀ theta_pos.le h 37
  have c : (4 : ℝ) * 3.8487917777767849051269231725 ^ 37 < 5^29 * 97.484 := by norm_num
  exact (not_lt_of_ge g) ((mul_le_mul_of_nonneg_left q (by norm_num : (0 : ℝ) ≤ 4)).trans_lt
    (c.trans (mul_lt_mul_of_pos_left t (by norm_num))))

end Shannon.Four
