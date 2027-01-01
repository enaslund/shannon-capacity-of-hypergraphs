module

public import CompleteGraph.Progress.Seeds
public import CompleteGraph.Progress.Data
public import CompleteGraph.Progress.Rate

@[expose] public section

/-! The interpolation bound for the ordered relation. -/

noncomputable section
namespace Shannon.Complete.Growth.Curve
open Real Profiles LogBounds

lemma transfer {n : ℕ} [NeZero n] {q h : ℝ} (H : Profile q h) :
    h + q * log (o n) ≤ log (o (n+1)) :=
  (H _ (o_pos n)).trans (log_le_log (one_pos.trans_le (one_le_F _)) (ordered_step n))

theorem ordered_ten : orderedDeficit 10 ≤ 0.141 := by
  have a := transfer (n := 3) P2441.lower
  have b := transfer (n := 4) P2441.lower
  have c := transfer (n := 5) P2441.lower
  have d := transfer (n := 6) P2441.lower
  have e := transfer (n := 7) P2548.lower
  have f := transfer (n := 8) P2633.lower
  have g := transfer (n := 9) P2700.lower
  norm_num at a b c d e f g
  unfold orderedDeficit
  linarith only [ten.2,ordered_three,a,b,c,d,e,f,g]

theorem ordered_nine : orderedDeficit 9 < 9.36 * ((9:ℝ)+4)^(-p) := by
  have a := transfer (n := 3) P2441.lower
  have b := transfer (n := 4) P2441.lower
  have c := transfer (n := 5) P2441.lower
  have d := transfer (n := 6) P2441.lower
  have e := transfer (n := 7) P2548.lower
  have f := transfer (n := 8) P2633.lower
  have h := finite_cost 1591 130 (by decide +kernel)
  norm_num at a b c d e f h ⊢
  unfold orderedDeficit
  linarith only [ten.2,ordered_three,a,b,c,d,e,f,h]

theorem ordered_late {n : ℕ} (hn : 9 ≤ n) :
    orderedDeficit n < 9.36 * ((n:ℝ)+4)^(-p) := by
  rcases hn.eq_or_lt with rfl|h
  · exact ordered_nine
  obtain ⟨v,start,H⟩ := period
  exact rate (by norm_num) H orderedDeficit ordered_anti ordered_decrease
    (by decide) h ordered_ten (by norm_num) (by push_cast; linarith)

lemma lower_shift {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : d < 9.36 * b^(-p)) :
    d < 9.36 * a^(-p) :=
  h.trans_le (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ha hab
    (neg_nonpos.mpr p_pos.le)) (by norm_num))

theorem ordered_early {n : ℕ} (hn : 2 ≤ n) (hi : n < 9) :
    orderedDeficit n < 9.36 * ((n:ℝ)+3)^(-p) := by
  have a := transfer (n := 3) P2441.lower
  have b := transfer (n := 4) P2441.lower
  have c := transfer (n := 5) P2441.lower
  have d := transfer (n := 6) P2441.lower
  have e := transfer (n := 7) P2548.lower
  norm_num at a b c d e
  unfold orderedDeficit
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := finite_cost 7000 50 (by decide +kernel)
    have l := lower 158 100 457000000000000 (by decide +kernel)
    have w := log_le_log (by norm_num : (0:ℝ) < 1.58)
      (show (1.58:ℝ) ≤ o 2 by rw [o_two]; linarith only [solstice])
    norm_num at h l w ⊢
    linarith only [ten.2,h,l,w]
  · have h := finite_cost 5013 60 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,h]
  · have h := finite_cost 3924 70 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,a,h]
  · have h := finite_cost 3132 80 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,a,b,h]
  · have h := finite_cost 2556 90 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,a,b,c,h]
  · have h := finite_cost 2138 100 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,a,b,c,d,h]
  · have h := finite_cost 1828 110 (by decide +kernel)
    norm_num at h ⊢
    linarith only [ten.2,ordered_three,a,b,c,d,e,h]

theorem ordered_from_two {n : ℕ} (hn : 2 ≤ n) :
    orderedDeficit n < 9.36 * ((n:ℝ)+3)^(-p) := by
  rcases lt_or_ge n 9 with lo|hi
  · exact ordered_early hn lo
  · exact lower_shift (by positivity) (by linarith) (ordered_late hi)

theorem ordered_all {n : ℕ} (hn : 0 < n) :
    orderedDeficit n < 9.36 * ((n:ℝ)+2)^(-p) := by
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl|h
  · have u := finite_cost 11520 30 (by decide +kernel)
    unfold orderedDeficit
    rw [o_one,log_one]
    norm_num at u ⊢
    linarith only [ten.2,u]
  · exact lower_shift (by positivity) (by linarith) (ordered_from_two h)

end Shannon.Complete.Growth.Curve
