module

public import CompleteGraph.Finite.Entropy

@[expose] public section

/-!
# Moving budget between the three lists

Scaling a reference distribution by exp(−s) adds s to that slot's
mean log cost. This lets us give both short slots extra budget at
the expense of the long slot when its share is at least as large.
-/

noncomputable section
namespace Shannon.Complete.Trial
open Real Finset FiniteColumns

variable {Ω Q : Type} [Fintype Ω] [Fintype Q] {n : ℕ} {p : Ω → ℝ}
  (A : Slot E n p Q) (s : ℝ)

def adjust : Slot E n p Q where
  ask := A.ask
  list := A.list
  D u := A.D u * exp s
  Dpos u := mul_pos (A.Dpos u) (exp_pos s)
  ref x := A.ref x / exp s
  ref_nonneg x := div_nonneg (A.ref_nonneg x) (exp_pos _).le
  projection x g hg := by
    have e := div_le_div_of_nonneg_right (A.projection x g hg) (exp_pos s).le
    simp only [sum_div,mul_div_right_comm _ (g _)] at e
    simpa only [← div_div,div_mul_eq_mul_div] using e

lemma adjust_cost (h : A.cost ≤ 1 + s) : (adjust A s).cost ≤ 1 := by
  simp only [Slot.cost,adjust,div_mul_eq_mul_div,← sum_div]
  exact (div_le_one (exp_pos _)).mpr (h.trans (by rw [add_comm]; exact add_one_le_exp _))

lemma adjust_fee (hp : ∑ i, p i = 1) : fee (adjust A s) = fee A + s := by
  simp only [fee,adjust,log_mul (A.Dpos _).ne' (exp_pos _).ne',log_exp,mul_add,
    sum_add_distrib,← sum_mul,hp,one_mul]

variable {Q' Q'' : Type} [Fintype Q'] [Fintype Q''] (B : Slot E n p Q')
  (C : Slot E n p Q'')

/-- Only the sum of the three budget changes needs to vanish.
The long list has the largest share and the tightest budget. -/
theorem budget [NeZero n] {a b T M : ℝ} (hn : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (one : a+a+b = 1)
    (hs : 0 ≤ s) (ca : A.cost ≤ 1+s) (cb : B.cost ≤ 1+s) (cc : C.cost ≤ 1+(-2*s))
    (h : a*(fee A+fee B) + b*fee C + T ≤ M)
    (fit : FiniteColumns.Valid A B C a a b T) : k n ≤ exp M := by
  refine FiniteColumns.capacity (adjust A s) (adjust B s) (adjust C (-2*s)) hn hp
    ha ha (ha.trans hab) one (adjust_cost _ _ ca) (adjust_cost _ _ cb)
    (adjust_cost _ _ cc) ?_ fit
  rw [adjust_fee _ _ hp,adjust_fee _ _ hp,adjust_fee _ _ hp]
  linarith only [h,mul_le_mul_of_nonneg_right hab hs]

end Shannon.Complete.Trial
