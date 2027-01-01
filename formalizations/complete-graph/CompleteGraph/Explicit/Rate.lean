module

public import CompleteGraph.Explicit.Formula

@[expose] public section

/-!
# Rationalizing the logarithmic correction

For x between zero and one, exp x ≤ 1+x/(1−x/2). This keeps the
constant term and the first two correction terms of the series.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Explicit
open Real Finset

lemma exp_fraction {x : ℝ} (h : 0 ≤ x) (ht : x ≤ 1) :
    exp x ≤ 1+x/(1-x/2) := by
  have e := exp_bound' h ht (show 0 < 3 by decide)
  norm_num [sum_range_succ,Nat.factorial] at e
  refine e.trans ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < 1-x/2)]
  linarith only [pow_nonneg h 3,pow_nonneg h 4]

lemma round_rate {a b A B y z : ℝ} (ha : exp a < A)
    (hb : 0 ≤ b) (hB : A*b ≤ B) (hy : 0 < y) (hz : 0 < z)
    (he : b ≤ y) (ht : z ≤ y-b/2) :
    exp (a+b/y) < A+B/z := by
  have h : 0 ≤ b/y := by positivity
  have hl := exp_fraction h ((div_le_one hy).mpr he)
  have h0 : 0 < A := (exp_pos _).trans ha
  rw [exp_add]
  refine (mul_lt_mul_of_pos_right ha (exp_pos _)).trans_le ?_
  refine (mul_le_mul_of_nonneg_left hl h0.le).trans ?_
  have hh : b/y/(1-b/y/2) = b/(y-b/2) := by
    have : 0 < y-b/2 := hz.trans_le ht
    have : 0 < 1-b/y/2 := by linarith only [(div_le_one hy).mpr he]
    field_simp
  rw [hh,mul_add,mul_one,← mul_div_assoc]
  exact add_le_add le_rfl ((div_le_div_iff₀ (hz.trans_le ht) hz).mpr
    (mul_le_mul hB ht hz.le ((mul_nonneg h0.le hb).trans hB)))

variable {P : Profiles} {d : Deck} {n : ℕ} {u v r s X Y p q : ℝ}

/-- The bound has an explicit denominator. Its limiting coefficient is A. -/
theorem rate (h : Inputs P d u v r s X Y p q) (hn : 4 ≤ n)
    {A B c : ℝ} (ha : exp (base X Y p q) < A)
    (hb : 0 ≤ correction X Y p q) (hB : A*correction X Y p q ≤ B)
    (hc : beta X Y + correction X Y p q/2 ≤ c)
    (hv : v ≤ (n:ℝ)-r) (hl : Y < log ((n:ℝ)-r))
    (hz : c < log ((n:ℝ)-r)) (he : beta X Y + correction X Y p q ≤ log ((n:ℝ)-r)) :
    k n ^ 3 < ((n:ℝ)-r) * (A+B/(log ((n:ℝ)-r)-c)) := by
  refine (formula h hn (sub_add_cancel (n:ℝ) r).symm hv hl).trans_lt ?_
  apply mul_lt_mul_of_pos_left _ (h.pos.trans_le (h.order.trans hv))
  exact round_rate ha hb hB (by linarith only [hc,hz,hb]) (sub_pos.mpr hz)
    (by linarith only [he]) (by linarith only [hc])

end Shannon.Complete.Trial.Table.Explicit
