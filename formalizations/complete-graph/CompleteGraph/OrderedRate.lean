module

public import CompleteGraph.Envelope
public import CompleteGraph.Rate
public import CompleteGraph.Ordered

@[expose] public section

/-!
# The same rate for the unique-maximum restriction

At alphabet sizes two through five we use the binary unit estimate,
one secant and two evaluations of a supporting line. The general
inverse-power estimate then applies from size five.
-/

noncomputable section
namespace Shannon.Complete
open Real LogBounds

namespace Growth

def orderedDeficit (n : ℕ) := log 10 / 2 - log (o n)

theorem ordered_anti {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    orderedDeficit n ≤ orderedDeficit m := by
  have : NeZero m := ⟨hm.ne'⟩
  exact sub_le_sub_left (log_le_log (o_pos m) (o_mono hm hn)) _

theorem ordered_decrease (n : ℕ) [NeZero n] :
    gain (orderedDeficit n) ≤ orderedDeficit n - orderedDeficit (n+1) := by
  unfold orderedDeficit
  rw [gain_log (o_pos n)]
  linarith only [log_le_log (one_pos.trans_le (one_le_F _)) (ordered_step n)]

theorem ordered_three : 0.65 ≤ log (o 3) := by
  have h := F_secant zero_le_one (one_le_F 1)
  have s := ordered_step 2
  rw [o_two] at s
  have m : 1.92 ≤ o 3 := by nlinarith only [h,s,solstice,one_le_F 1]
  have l := lower 192 100 650000000000000 (by decide +kernel)
  norm_num at l m ⊢
  exact l.trans (log_le_log (by norm_num) m)

theorem ordered_initial : orderedDeficit 5 < 0.315 := by
  have s (i : ℕ) [NeZero i] :=
    (Profiles.P2441.lower (o i) (o_pos i)).trans
      (log_le_log (one_pos.trans_le (one_le_F _)) (ordered_step i))
  have a := s 3
  have b := s 4
  norm_num at a b
  unfold orderedDeficit
  linarith only [ordered_three,a,b,ten.2]

theorem ordered_start : 8 * (0.38027 * δ) ≤ (0.315:ℝ)^(-δ) := by
  have h := lower 1000 315 1150000000000000 (by decide +kernel)
  have l : 1.15 ≤ log (0.315:ℝ)⁻¹ := by norm_num at h ⊢; exact h
  refine le_trans (b := (2:ℝ)) (by linarith only [δ_bounds.2]) ?_
  apply le_rpow_of_log_le (by norm_num)
  have k := mul_le_mul δ_bounds.1 l (by norm_num) δ_pos.le
  rw [log_inv] at k
  linarith only [two.2,k]

theorem ordered_shift {n : ℕ} (hn : 5 ≤ n) :
    orderedDeficit n < 9.6065 * ((n:ℝ)+3)^(-(log 3/log 2)) := by
  have hd := δ_pos
  have h : orderedDeficit n < (0.38027*δ*((n:ℝ)+3))^(-(log 3/log 2)) := by
    refine deficit_of_inverse (by positivity) fun pos => ?_
    have q := envelope.accumulate_for orderedDeficit ordered_anti ordered_decrease
      (by decide) hn ordered_initial le_rfl pos
    push_cast at q
    linarith only [q,ordered_start]
  rw [mul_rpow (by positivity) (by positivity)] at h
  exact h.trans (mul_lt_mul_of_pos_right rounded (by positivity))

theorem ordered_lower_iff {n : ℕ} [NeZero n] {d : ℝ} :
    √10 * exp (-d) < o n ↔ orderedDeficit n < d := by
  rw [← log_lt_log_iff (by positivity) (o_pos n),log_mul (by positivity) (by positivity),
    log_sqrt (by norm_num),log_exp,orderedDeficit]
  constructor <;> intro <;> linarith

end Growth

open Growth

theorem lower_ordered_shifted {n : ℕ} (hn : 5 ≤ n) :
    √10 * exp (-9.6065 * ((n:ℝ)+3)^(-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨by omega⟩
  rw [neg_mul,ordered_lower_iff]
  exact ordered_shift hn

theorem lower_ordered {n : ℕ} (hn : 0 < n) :
    √10 * exp (-9.6065 * (n:ℝ)^(-(log 3/log 2))) < o n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [neg_mul,ordered_lower_iff]
  have p : 0 < log 3 / log 2 := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases h : 5 ≤ n
  · exact (ordered_shift h).trans_le (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos np (by linarith) (neg_nonpos.mpr p.le)) (by norm_num))
  have q : log 3 / log 2 ≤ 2 := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    linarith only [two.1,three.2]
  have small {a : ℝ} (ha : 1 ≤ a) (h : (n:ℝ) ≤ a) :
      (a^2)⁻¹ ≤ (n:ℝ)^(-(log 3/log 2)) := by
    refine le_trans ?_ (rpow_le_rpow_of_nonpos np h (neg_nonpos.mpr p.le))
    simpa only [rpow_neg (zero_le_one.trans ha),rpow_two] using
      rpow_le_rpow_of_exponent_le ha (neg_le_neg q)
  by_cases h2 : n ≤ 2
  · have u := small (by norm_num : (1:ℝ) ≤ 2) (by exact_mod_cast h2)
    unfold orderedDeficit
    linarith only [ten.2,u,log_nonneg (one_le_o n)]
  have u := small (by norm_num : (1:ℝ) ≤ 4) (by exact_mod_cast (show n ≤ 4 by omega))
  have i := ordered_anti (m := 3) (n := n) (by decide) (by omega)
  unfold orderedDeficit at i ⊢
  linarith only [i,ten.2,ordered_three,u]

end Shannon.Complete
