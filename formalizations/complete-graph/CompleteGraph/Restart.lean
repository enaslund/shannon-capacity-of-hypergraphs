module

public import CompleteGraph.Projective
public import CompleteGraph.General

@[expose] public section

/-!
# Restart the lower bound from any positive alphabet and any strict seed

The supporting lines cover small deficits. For larger deficits at least
four letters are impossible. The first three steps have enough slack
to prove the same increase of the inverse power directly.
-/

noncomputable section
namespace Shannon.Complete
open Real LogBounds

namespace Growth

private lemma upper_inv {x a b y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : log x⁻¹ ≤ a) (e : b ≤ log y) (ha : 0 ≤ a) (hle : 0.63092976*a ≤ b) :
    x^(-δ) ≤ y := by
  rw [← log_le_log_iff (rpow_pos_of_pos hx _) hy,log_rpow hx]
  rw [log_inv] at h
  linarith only [mul_le_mul_of_nonneg_left h δ_pos.le,
    mul_le_mul_of_nonneg_right δ_bounds.2 ha,hle,e]

private lemma lower_inv {x a b y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : a ≤ log x⁻¹) (e : log y ≤ b) (ha : 0 ≤ a) (hle : b ≤ 0.63092975*a) :
    y ≤ x^(-δ) := by
  rw [← log_le_log_iff hy (rpow_pos_of_pos hx _),log_rpow hx]
  rw [log_inv] at h
  linarith only [mul_le_mul_of_nonneg_left h δ_pos.le,
    mul_le_mul_of_nonneg_right δ_bounds.1 ha,hle,e]

private lemma bridge {x y a b p q : ℝ} (hx : a ≤ x) (hy : y ≤ b) (pos : 0 < y)
    (ha : 0 < a) (up : a^(-δ) ≤ p) (lo : q ≤ b^(-δ)) (h : p+0.24 ≤ q) :
    x^(-δ) + 0.38027*δ ≤ y^(-δ) := by
  have neg := neg_nonpos.mpr δ_pos.le
  have l := (rpow_le_rpow_of_nonpos ha hx neg).trans up
  have u := lo.trans (rpow_le_rpow_of_nonpos pos hy neg)
  linarith only [l,h,u,δ_bounds.2]

private lemma start_one (h : 0 < deficit 2) :
    (deficit 1)^(-δ) + 0.38027*δ ≤ (deficit 2)^(-δ) := by
  have x : 1 ≤ deficit 1 := by
    rw [deficit,k_one,log_one]
    linarith only [ten.1]
  have y : deficit 2 ≤ 0.5 := by
    rw [deficit,k_two]
    linarith only [ten.2,two.1]
  refine bridge (p := 1) (q := 1.5) x y h (by norm_num) (by simp) ?_ (by norm_num)
  have e := upper 15 10 406000000000000 (by decide +kernel)
  norm_num at e
  apply lower_inv (a := 0.6931471803) (b := 0.406) <;> norm_num
  · simpa only [show (0.6931471803:ℝ) = 6931471803 / 10000000000 by norm_num] using two.1
  · exact e

private lemma start_two (h : 0 < deficit 3) :
    (deficit 2)^(-δ) + 0.38027*δ ≤ (deficit 3)^(-δ) := by
  have x : 0.45 ≤ deficit 2 := by
    rw [deficit,k_two]
    linarith only [ten.1,two.2]
  have y : deficit 3 ≤ 0.36 := by
    have p : 2.208 ≤ k 3 := by nlinarith only [projective,four_unit,k_pos 3]
    have e := lower 2208 1000 792000000000000 (by decide +kernel)
    norm_num at e p
    unfold deficit
    linarith only [ten.2,log_le_log (by norm_num) p,e]
  refine bridge (p := 1.656) (q := 1.90) x y h (by norm_num) ?_ ?_ (by norm_num)
  · have l := upper 100 45 798600000000000 (by decide +kernel)
    have u := lower 1656 1000 504300000000000 (by decide +kernel)
    norm_num at l u
    apply upper_inv (a := 0.7986) (b := 0.5043) <;> norm_num <;> assumption
  · have l := lower 100 36 1021000000000000 (by decide +kernel)
    have u := upper 19 10 642000000000000 (by decide +kernel)
    norm_num at l u
    apply lower_inv (a := 1.021) (b := 0.642) <;> norm_num <;> assumption

private lemma start_three (x : 0.315 ≤ deficit 3) (h : 0 < deficit 4) :
    (deficit 3)^(-δ) + 0.38027*δ ≤ (deficit 4)^(-δ) := by
  refine bridge (p := 2.08) (q := 2.33) x initial.le h (by norm_num) ?_ ?_ (by norm_num)
  · have l := upper 1000 315 1156000000000000 (by decide +kernel)
    have u := lower 208 100 732000000000000 (by decide +kernel)
    norm_num at l u
    apply upper_inv (a := 1.156) (b := 0.732) <;> norm_num <;> assumption
  · have l := lower 100 26 1347000000000000 (by decide +kernel)
    have u := upper 233 100 846000000000000 (by decide +kernel)
    norm_num at l u
    apply lower_inv (a := 1.347) (b := 0.846) <;> norm_num <;> assumption

theorem step_all {n : ℕ} (hn : 0 < n) (h : 0 < deficit (n+1)) :
    (deficit n)^(-δ) + 0.38027*δ ≤ (deficit (n+1))^(-δ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have pos := h.trans_le (deficit_anti hn (Nat.le_succ n))
  rcases le_total (deficit n) 0.315 with l|u
  · exact increment pos h ((envelope pos l).trans (decrease n))
  have small : n ≤ 3 := by
    by_contra! big
    linarith only [u,deficit_anti (by decide : 0 < 4) big,initial]
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl
  · exact start_one h
  · exact start_two h
  · exact start_three u h

theorem accumulate_all {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {d : ℝ}
    (seed : deficit m < d) (pos : 0 < deficit n) :
    d^(-δ) + 0.38027*δ*((n:ℝ)-m) < (deficit n)^(-δ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sub_self,mul_zero,add_zero]
    exact rpow_lt_rpow_of_neg pos seed (neg_neg_of_pos δ_pos)
  | succ n hn ih =>
    have prev := pos.trans_le (deficit_anti (hm.trans_le hn) (Nat.le_succ n))
    have step := step_all (hm.trans_le hn) pos
    push_cast
    linarith only [ih prev,step]

end Growth

open Growth

/-- Any strict lower bound b below √10 can seed the rate. -/
theorem lower_restart {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    {b : ℝ} (hb : 0 < b) (h : b < k m) (hs : b < √10) :
    √10 * exp (-(((log (√10/b))^(-δ) + 0.38027*δ*((n:ℝ)-m))^(-(log 3/log 2)))) < k n := by
  have : NeZero n := ⟨(hm.trans_le hn).ne'⟩
  have pos := log_pos ((one_lt_div hb).mpr hs)
  have hmn : 0 ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hn)
  have hd := δ_pos
  refine lower_iff.mpr (deficit_of_inverse (by positivity) (accumulate_all hm hn ?_))
  rw [log_div (by positivity) hb.ne',log_sqrt (by norm_num),deficit]
  exact sub_lt_sub_left (log_lt_log hb h) _

end Shannon.Complete
