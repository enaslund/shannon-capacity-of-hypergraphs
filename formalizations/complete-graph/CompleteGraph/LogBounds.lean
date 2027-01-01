module

public import CompleteGraph.Weighted
public import Shannon.FlowerLog

@[expose] public section

/-!
# Directed bounds on logarithms

All arguments and certificates at this interface are rational.
The integer logarithm estimate in FlowerLog uses a proved lower
approximation. Reversing the ratio gives an upper approximation.
-/

namespace Shannon.Complete.LogBounds
open Real Flower.Stream

theorem lower (a b q : ℕ)
    (e : 0 < a ∧ 0 < b ∧ q + (ratio a b).loss ≤ (ratio a b).gain) :
    (q:ℝ)/10^15 ≤ log ((a:ℝ)/b) := by
  obtain ⟨ha,hb,h⟩ := e
  have k := ratio_le ha hb
  have i : (q:ℝ)+(ratio a b).loss ≤ (ratio a b).gain := by exact_mod_cast h
  rw [log_div (by positivity) (by positivity),div_le_iff₀ (by norm_num)]
  norm_num only [precision,Nat.cast_pow,Nat.cast_ofNat] at k
  linarith only [k,i]

theorem upper (a b q : ℕ)
    (e : 0 < a ∧ 0 < b ∧ (ratio b a).loss ≤ (ratio b a).gain + q) :
    log ((a:ℝ)/b) ≤ (q:ℝ)/10^15 := by
  obtain ⟨ha,hb,h⟩ := e
  have k := ratio_le hb ha
  have i : ((ratio b a).loss:ℝ) ≤ (ratio b a).gain+q := by exact_mod_cast h
  rw [log_div (by positivity) (by positivity),le_div_iff₀ (by norm_num)]
  norm_num only [precision,Nat.cast_pow,Nat.cast_ofNat] at k
  linarith only [k,i]

theorem two : 0.6931471803 ≤ log 2 ∧ log 2 ≤ 0.6931471808 := by
  have h := lower 2 1 693147180300000 (by decide +kernel)
  have k := upper 2 1 693147180800000 (by decide +kernel)
  norm_num at h k
  exact ⟨by linarith,by linarith⟩

theorem three : 1.0986122884 ≤ log 3 ∧ log 3 ≤ 1.0986122889 := by
  have h := lower 3 1 1098612288400000 (by decide +kernel)
  have k := upper 3 1 1098612288900000 (by decide +kernel)
  norm_num at h k
  exact ⟨by linarith,by linarith⟩

theorem ten : 2.3025850926 ≤ log 10 ∧ log 10 ≤ 2.3025850933 := by
  have h := lower 10 1 2302585092600000 (by decide +kernel)
  have k := upper 10 1 2302585093300000 (by decide +kernel)
  norm_num at h k
  exact ⟨by linarith,by linarith⟩

theorem lower_F {t b : ℝ} (hb : 0 < b) (h : log b < log (F t)) : b < F t :=
  (log_lt_log_iff hb (one_pos.trans_le (one_le_F t))).mp h

end Shannon.Complete.LogBounds
