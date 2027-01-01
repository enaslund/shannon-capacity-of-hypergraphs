module

public import CompleteGraph.Finite.Fits
public import CompleteGraph.Transfer

@[expose] public section

/-!
# Expected log costs for finite columns

Each slot has reference cost at most one. Compare the log of its
pivot payment to the log of its trial factor using log y ≤ y−1.
Summing over independent trials and then over all codewords gives a
capacity bound without a multiplicative error.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial Finset Real

variable {Ω Q Q' Q'' ι : Type} [Fintype Ω] [Fintype Q] [Fintype Q'] [Fintype Q'']
  [Fintype ι] {n d : ℕ} {p : Ω → ℝ}

lemma mean_one (hp : ∑ u, p u = 1) (f : Ω → ℝ) (i : Fin d) :
    ∑ u : Fin d → Ω, joint (fun _ => p) u * f (u i) = ∑ j, p j * f j := by
  let g (k : Fin d) (j : Ω) := p j * if k = i then f j else 1
  have e (u : Fin d → Ω) : joint (fun _ => p) u * f (u i) = joint g u := by
    simp only [joint,g,prod_mul_distrib]
    rw [prod_ite_eq' _ _ (fun j => f (u j)),ite_eq_left (mem_univ _)]
  simp_rw [e]
  rw [joint_sum,← mul_prod_erase _ _ (mem_univ i)]
  have other : ∏ j ∈ univ.erase i, ∑ a, g j a = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp [g,(mem_erase.mp hj).1,hp]
  rw [other,mul_one]
  simp [g]

variable (A : Slot E n p Q) (B : Slot E n p Q') (C : Slot E n p Q'')

def fee := ∑ u, p u * log (A.D u)

lemma fee_word (hp : ∑ u, p u = 1) (d : ℕ) :
    ∑ u : Fin d → Ω, joint (fun _ => p) u * log (A.denom u) = (d:ℝ)*fee A := by
  unfold Slot.denom
  simp_rw [log_prod (fun i _ => (A.Dpos _).ne'),mul_sum]
  rw [sum_comm]
  simp_rw [mean_one hp (fun u => log (A.D u))]
  simp [fee]

variable (w : ι → Fin d → Fin n)

def paidLog (x : ι) := ∑ u : Fin d → Ω, joint (fun _ => p) u * log (A.charge w x u)

lemma compare (hn : ∀ u, 0 ≤ p u) (hp : ∑ u, p u = 1) (x : ι)
    (pos : ∀ u, 0 < A.charge w x u) (M : ℝ) :
    paidLog A w x + (d:ℝ)*M - (d:ℝ)*fee A ≤ debit A w (exp M) 1 x - 1 := by
  have unit : ∑ u : Fin d → Ω, joint (fun _ => p) u = 1 := by
    simp [joint_const,hp]
  have h (u : Fin d → Ω) :
      log (A.charge w x u) + (d:ℝ)*M - log (A.denom u) ≤
      A.charge w x u / A.denom u * (exp M ^ d / (1:ℝ)^d) - 1 := by
    rw [one_pow,div_one]
    have g := log_le_sub_one_of_pos
      (mul_pos (div_pos (pos u) (A.denom_pos u)) (pow_pos (exp_pos M) d))
    rw [log_mul (div_pos (pos u) (A.denom_pos u)).ne' (by positivity),
      log_div (pos u).ne' (A.denom_pos u).ne',log_pow,log_exp] at g
    linarith only [g]
  have k := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (h u) (joint_nonneg _ (fun _ => hn) u)
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib] at k
  rw [← sum_mul,unit,one_mul,fee_word A hp] at k
  exact k

variable {a b c T M : ℝ}

def Valid (a b c T : ℝ) := ∀ (x : Fin n) (u : Ω), Nonempty
  (Fit (A.list (A.ask x u)) (B.list (B.ask x u)) (C.list (C.ask x u)) x a b c T)

lemma word (hn : ∀ u, 0 ≤ p u) (hp : ∑ u, p u = 1) (hw : IsCode (K n) w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (one : a+b+c = 1)
    (h : a*fee A + b*fee B + c*fee C + T ≤ M)
    (valid : Valid A B C a b c T) (x : ι) :
    1 ≤ a * debit A w (exp M) 1 x + b * debit B w (exp M) 1 x +
      c * debit C w (exp M) 1 x := by
  have g (u : Fin d → Ω) :
      0 < A.charge w x u ∧ 0 < B.charge w x u ∧ 0 < C.charge w x u ∧
      -(d:ℝ)*T ≤ a*log (A.charge w x u) + b*log (B.charge w x u) + c*log (C.charge w x u) :=
    word_price hw x ha hb hc (fun i => (valid (w x i) (u i)).some)
  have unit : ∑ u : Fin d → Ω, joint (fun _ => p) u = 1 := by simp [joint_const,hp]
  have low : -(d:ℝ)*T ≤ a*paidLog A w x + b*paidLog B w x + c*paidLog C w x := by
    calc
      _ = ∑ u : Fin d → Ω, joint (fun _ => p) u * (-(d:ℝ)*T) := by
        rw [← sum_mul,unit,one_mul]
      _ ≤ _ := by
        unfold paidLog
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_le_sum
        intro u _
        convert mul_le_mul_of_nonneg_left (g u).2.2.2 (joint_nonneg _ (fun _ => hn) u) using 1
        ring
  have e := mul_le_mul_of_nonneg_left (compare A w hn hp x (fun u => (g u).1) M) ha
  have f := mul_le_mul_of_nonneg_left (compare B w hn hp x (fun u => (g u).2.1) M) hb
  have k := mul_le_mul_of_nonneg_left (compare C w hn hp x (fun u => (g u).2.2.1) M) hc
  linarith only [low,e,f,k,one,congrArg (fun z => z*d*M) one,
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)]

theorem capacity [NeZero n] (hn : ∀ u, 0 ≤ p u) (hp : ∑ u, p u = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (one : a+b+c = 1)
    (ca : A.cost ≤ 1) (cb : B.cost ≤ 1) (cc : C.cost ≤ 1)
    (h : a*fee A + b*fee B + c*fee C + T ≤ M)
    (valid : Valid A B C a b c T) : k n ≤ exp M := by
  apply capacity_le (exp_pos _).le
  intro d hd ι f w hw
  have e := sum_le_sum (s := univ) fun x _ => word A B C w hn hp hw ha hb hc one h valid x
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← mul_sum] at e
  refine e.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (single_slot A w hn zero_lt_one (exp_pos M).le ca) ha)
    (mul_le_mul_of_nonneg_left (single_slot B w hn zero_lt_one (exp_pos M).le cb) hb))
    (mul_le_mul_of_nonneg_left (single_slot C w hn zero_lt_one (exp_pos M).le cc) hc)).trans_eq ?_)
  rw [← add_mul,← add_mul,one,one_mul]

end Shannon.Complete.FiniteColumns
