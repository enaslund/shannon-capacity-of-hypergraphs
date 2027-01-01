module

public import CompleteGraph.Arms.Products

@[expose] public section

/-!
# Three cutoffs for one common list and two matrix lists

Prices are stored as logarithms. In a word of length d the logarithmic
price is the sum over the d positions. Every supported term must meet at
least one cutoff. Counting these words gives a factor of three, removed
by taking arbitrary Cartesian powers of the original code.
-/

noncomputable section
namespace Shannon.Complete.Arms
open Real Finset

variable {R α U I : Type} [Field R] [Fintype α] [Fintype U]

def expensive (p : α → ℝ) (d : ℕ) (r : ℝ) :=
  univ.filter fun w : Fin d → α => (d:ℝ)*r ≤ ∑ i, p (w i)

theorem count (p : α → ℝ) {v a : ℝ} (h : ∑ i, exp (p i) ≤ v * exp a)
    (d : ℕ) (z : ℝ) :
    ((expensive p d (a-z)).card:ℝ) ≤ v^d * exp z ^ d := by
  classical
  let E := expensive p d (a-z)
  have he (x) (hx : x ∈ E) :
      exp ((d:ℝ)*(a-z)) ≤ ∏ i, exp (p (x i)) := by
    rw [← exp_sum]
    exact exp_le_exp.mpr (mem_filter.mp hx).2
  have s := sum_le_sum he
  have u : ∑ x ∈ E, ∏ i, exp (p (x i)) ≤ (v * exp a)^d := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun i _ _ => by positivity).trans ?_
    rw [← Fintype.prod_sum (fun (_ : Fin d) (j : α) => exp (p j))]
    simpa using pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) h d
  have m := s.trans u
  rw [sum_const,nsmul_eq_mul,exp_nat_mul,exp_sub,div_pow,mul_pow,← mul_div_assoc,
    div_le_iff₀ (by positivity),mul_right_comm] at m
  exact le_of_mul_le_mul_right m (pow_pos (exp_pos a) d)

structure Budget (D : Test R α U) (s t a b : ℝ) where
  A : α → ℝ
  B : α × U → ℝ
  C : α × U → ℝ
  small : ∑ i, exp (A i) ≤ exp a
  left : ∑ i, exp (B i) ≤ Fintype.card U * exp b
  right : ∑ i, exp (C i) ≤ Fintype.card U * exp b
  paid : ∀ l j k, D.value l j k ≠ 0 → 0 ≤ s*A l + t*B j + t*C k

namespace Budget

variable {D : Test R α U} {s t a b : ℝ}
variable (P : Budget D s t a b) (hs : 0 < s) (ht : 0 < t) (unit : s+t+t = 1)

include hs ht unit in
lemma covers {d : ℕ} (l : Fin d → α) (j k : Fin d → α × U)
    (hl : l ∉ expensive P.A d (a-(s*a+t*b+t*b)))
    (hj : j ∉ expensive P.B d (b-(s*a+t*b+t*b)))
    (hk : k ∉ expensive P.C d (b-(s*a+t*b+t*b))) : D.entry l j k = 0 := by
  by_contra ne
  have p := sum_nonneg (s := univ) fun i hi => P.paid _ _ _ (prod_ne_zero_iff.mp ne i hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at p
  simp only [expensive,mem_filter,mem_univ,true_and,not_le] at hl hj hk
  have h := add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hl hs)
    (mul_lt_mul_of_pos_left hj ht)) (mul_lt_mul_of_pos_left hk ht)
  linarith only [p,h,congrArg (fun r : ℝ => r*d*(s*a+t*b+t*b)) unit]

include hs ht unit P in
theorem finite [DecidableEq U] [Nonempty U] (fit : D.Fitted) [Fintype I]
    {d : ℕ} (w : I → Fin d → α) (hw : IsCode compatible w) :
    (Fintype.card I:ℝ) ≤ 3 * exp (s*a+t*b+t*b) ^ d := by
  classical
  let z := s*a+t*b+t*b
  let A := expensive P.A d (a-z)
  let B := expensive P.B d (b-z)
  let C := expensive P.C d (b-z)
  have m := diagonal (D.first w) (D.left w) (D.right w) D.entry A B C
    (fun l hl j hj k hk => P.covers hs ht unit _ _ _ hl hj hk) (fit.restrict hw)
  rw [Fintype.card_fun,Fintype.card_fin] at m
  have u : (Fintype.card I : ℝ) * (Fintype.card U : ℝ)^d ≤
      (A.card:ℝ) * (Fintype.card U : ℝ)^d + ((B.card:ℝ) + C.card) := by exact_mod_cast m
  have ca : (A.card:ℝ) ≤ exp z ^ d := by
    simpa using count P.A (v := 1) (a := a) (by simpa using P.small) d z
  have cb := count P.B P.left d z
  have cc := count P.C P.right d z
  have h : 0 < (Fintype.card U : ℝ)^d :=
    pow_pos (by exact_mod_cast Fintype.card_pos) d
  refine le_of_mul_le_mul_right ?_ h
  change (Fintype.card I:ℝ) * _ ≤ 3 * exp z ^ d * _
  change (B.card:ℝ) ≤ _ at cb
  change (C.card:ℝ) ≤ _ at cc
  linarith only [u,mul_le_mul_of_nonneg_right ca h.le,cb,cc]

include hs ht unit P in
theorem upper [DecidableEq U] [Nonempty U] (fit : D.Fitted)
    {n : ℕ} [NeZero n] (e : Fin n ↪ α) :
    k n ≤ exp (s*a+t*b+t*b) := by
  apply capacity_le (exp_pos _).le
  intro d _ ι f w hw
  let z := exp (s*a+t*b+t*b)
  have hz : 0 < z := exp_pos _
  by_contra! h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 3 ((one_lt_div (pow_pos hz d)).mpr h)
  obtain ⟨v,hv⟩ := hw.concatenate (le_refl (m*d))
  have ok : IsCode compatible (fun x i => e (v x i)) := by
    intro x y z h
    apply hv
    intro i
    simpa only [compatible,K,e.injective.eq_iff,ne_eq] using h i
  have bnd := P.finite hs ht unit fit _ ok
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm m d,pow_mul] at bnd
  rw [div_pow,lt_div_iff₀ (by positivity)] at hm
  exact hm.not_ge bnd

end Budget
end Shannon.Complete.Arms
