module

public import CompleteGraph.Marginal
public import CompleteGraph.Mean

@[expose] public section

/-!
# The three-slot transfer inequality

The first two slots have exponent a and the third has exponent b.
We permit both unequal slots and arbitrary nonnegative vertex weights.
The proof works directly on finite codes and incurs no prefactor.
-/

noncomputable section
namespace Shannon.Complete.Trial
open Finset ListPrice Real

variable {Ω Q₁ Q₂ Q₃ R : Type} [Fintype Ω] [Fintype Q₁] [Fintype Q₂] [Fintype Q₃]
  [Field R] {n : ℕ} {p : Ω → ℝ}
  (A : Slot R n p Q₁) (B : Slot R n p Q₂) (C : Slot R n p Q₃)

def skewMoment (a b : ℝ) : ℝ := ∑ u, p u * (A.D u^a * B.D u^a * C.D u^b)

def moment : ℝ := ∑ u, p u * (A.D u * B.D u * C.D u)

def LocalTests (t : Fin n → ℝ) (a b : ℝ) := ∀ (x : Fin n) (u : Ω), Nonempty
  (TripleTest (A.list (A.ask x u)) (B.list (B.ask x u)) (C.list (C.ask x u)) x (t x) a b)

def Tests (t : ℝ) := LocalTests A B C (fun _ => t) 1 1

variable {ι : Type} [Fintype ι] {d : ℕ} (w : ι → Fin d → Fin n)

lemma first_moment (d : ℕ) (m a b : ℝ) :
    ∑ u : Fin d → Ω, joint (fun _ => p) u *
      (A.denom u^a * B.denom u^a * C.denom u^b / m^d) = (skewMoment A B C a b)^d / m^d := by
  simp only [← mul_div_assoc,← sum_div]
  unfold skewMoment
  rw [← pow_sum]
  refine congrArg (· / m^d) (sum_congr rfl fun u _ => ?_)
  rw [prod_mul_distrib,prod_mul_distrib,finsetProd_rpow _ _ (fun i _ => (A.Dpos (u i)).le),
    finsetProd_rpow _ _ (fun i _ => (B.Dpos (u i)).le),
    finsetProd_rpow _ _ (fun i _ => (C.Dpos (u i)).le)]
  rfl

def debit (s h : ℝ) (x : ι) := ∑ u : Fin d → Ω, joint (fun _ => p) u *
    (A.charge w x u / A.denom u * (s^d/h^d))

lemma single_slot (hp : ∀ u, 0 ≤ p u) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hA : A.cost ≤ a) : ∑ x, debit A w s a x ≤ s^d := by
  unfold debit
  simp_rw [← mul_assoc,← sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ((A.total w hp).trans
    (pow_le_pow_left₀ A.nonneg hA d)) (by positivity)) ?_
  rw [mul_div_cancel₀ _ (pow_pos ha d).ne']

private lemma costs_pow {u v h a b : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : 0 < h)
    (hc : u^a*v^a*h^b ≤ 1) (d : ℕ) :
    (u^d)^a*(v^d)^a*(h^d)^b ≤ 1 := by
  have e := pow_le_pow_left₀ (by positivity) hc d
  rw [mul_pow,mul_pow,one_pow] at e
  rwa [← rpow_natCast_mul hu.le,← rpow_natCast_mul hv.le,← rpow_natCast_mul hh.le,
    mul_comm (d:ℝ),mul_comm (d:ℝ),rpow_mul_natCast hu.le,rpow_mul_natCast hv.le,
    rpow_mul_natCast hh.le]

variable (μ : Fin n → ℝ)

set_option maxHeartbeats 600000 in
theorem weighted_finite (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1) (hw : IsCode (K n) w)
    (hμ : ∀ i, 0 ≤ μ i) {a b t m s U V W : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+a+b = 3)
    (ht : 0 < t) (hm : 0 < m) (hs : 0 < s) (hs' : s^3*t = m)
    (hu : 0 < U) (hv : 0 < V) (hh : 0 < W) (hc : U^a*V^a*W^b ≤ 1)
    (hA : A.cost ≤ U) (hB : B.cost ≤ V) (hC : C.cost ≤ W)
    (hM : skewMoment A B C a b ≤ m)
    (hT : LocalTests A B C (fun x => t * (μ x)^3) a b) :
    ∑ x, ∏ i, μ (w x i) ≤ s^d := by
  let r (x : ι) := ∏ i, μ (w x i)
  have pos (x : ι) : 0 ≤ r x := prod_nonneg fun _ _ => hμ _
  have powerEq : (s^d)^3 * t^d = m^d := by rw [← pow_mul,mul_comm d,pow_mul,← mul_pow,hs']
  have hM₀ : 0 ≤ skewMoment A B C a b := sum_nonneg fun i _ =>
    mul_nonneg (hp i) (mul_nonneg (mul_nonneg (rpow_nonneg (A.Dpos _).le _)
      (rpow_nonneg (B.Dpos _).le _)) (rpow_nonneg (C.Dpos _).le _))
  have hM1 := (div_le_one (pow_pos hm d)).mpr (pow_le_pow_left₀ hM₀ hM d)
  let P : (Fin d → Ω) → ℝ := joint (fun _ => p)
  have ps : ∑ u, P u = 1 := by simp [P,joint_const,hp1]
  have pay (x : ι) (u : Fin d → Ω) : t^d * (r x)^3 ≤
      A.charge w x u ^a * B.charge w x u ^a * C.charge w x u ^b := by
    have k := pay_triple_at hw x (t := fun i => t*(μ (w x i))^3)
      (fun i => mul_nonneg ht.le (pow_nonneg (hμ _) _)) ha.le hb.le
      (fun i => (hT (w x i) (u i)).some)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow] at k
    exact k
  have per (x : ι) : 3*r x ≤ a*debit A w s U x + a*debit B w s V x + b*debit C w s W x := by
    have e := sum_le_sum (s := univ) fun u _ => mul_le_mul_of_nonneg_left
      (weighted_mean ha hb hab (pow_pos ht d) (pow_pos hm d) (pow_pos hs d) powerEq
        (pow_pos hu d) (pow_pos hv d) (pow_pos hh d) (costs_pow hu hv hh hc d)
        (A.denom_pos u) (B.denom_pos u) (C.denom_pos u)
        (A.charge_nonneg w x u) (B.charge_nonneg w x u) (C.charge_nonneg w x u)
        (pos x) (pay x u)) (show 0 ≤ P u from joint_nonneg _ (fun _ => hp) _)
    simp only [mul_add,sum_add_distrib,mul_left_comm (P _) a,mul_left_comm (P _) b,
      ← mul_sum,mul_assoc (P _) _ (r x) |>.symm] at e
    have lhs : ∑ u, P u * 4 * r x = 4 * r x := by rw [← sum_mul,← sum_mul,ps,one_mul]
    have rhs : ∑ u, P u * (A.denom u^a * B.denom u^a * C.denom u^b / m^d) * r x ≤ r x := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (pos x) ((first_moment A B C d m a b).le.trans hM1)
    unfold debit
    unfold P at e lhs rhs
    linarith only [e,lhs,rhs]
  have f := sum_le_sum (s := univ) fun x _ => per x
  simp only [sum_add_distrib,← mul_sum] at f
  change (∑ x, r x) ≤ _
  linarith only [f,mul_le_mul_of_nonneg_left (single_slot A w hp hu hs.le hA) ha.le,
    mul_le_mul_of_nonneg_left (single_slot B w hp hv hs.le hB) ha.le,
    mul_le_mul_of_nonneg_left (single_slot C w hp hh hs.le hC) hb.le,congrArg (· * s^d) hab]

/-- Passing from unit vertex weights to an unweighted capacity bound. -/
theorem skew_transfer [NeZero n] (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {a b t m U V W : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+a+b = 3)
    (ht : 0 < t) (hm : 0 < m)
    (hu : 0 < U) (hv : 0 < V) (hh : 0 < W) (hc : U^a*V^a*W^b ≤ 1)
    (hA : A.cost ≤ U) (hB : B.cost ≤ V) (hC : C.cost ≤ W)
    (hM : skewMoment A B C a b ≤ m) (hT : LocalTests A B C (fun _ => t) a b) :
    k n ^ 3 ≤ m/t := by
  let s := (m/t)^((3:ℝ)⁻¹)
  have hs : 0 < s := rpow_pos_of_pos (div_pos hm ht) _
  have he : s^3 = m/t := by
    simpa [s] using rpow_inv_natCast_pow (div_pos hm ht).le (by decide : (3:ℕ) ≠ 0)
  have ht' : s^3*t = m := by rw [he,div_mul_cancel₀ _ ht.ne']
  have h : k n ≤ s := by
    refine capacity_le hs.le fun _ _ _ _ w hw => ?_
    have st : LocalTests A B C (fun _ => t * (1:ℝ)^3) a b := by simpa using hT
    have f := weighted_finite A B C w (fun _ => 1) hp hp1 hw (fun _ => zero_le_one)
      ha hb hab ht hm hs ht' hu hv hh hc hA hB hC hM st
    simpa using f
  exact (pow_le_pow_left₀ (k_pos n).le h 3).trans_eq he

theorem transfer [NeZero n] (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {t m a b c : ℝ} (ht : 0 < t) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc' : a+b+c ≤ 3)
    (hA : A.cost ≤ a) (hB : B.cost ≤ b) (hC : C.cost ≤ c)
    (hM : moment A B C ≤ m) (hT : Tests A B C t) : k n ^ 3 ≤ m/t := by
  refine skew_transfer A B C hp hp1 zero_lt_one zero_lt_one (by norm_num) ht hm
    ha hb hc ?_ hA hB hC ?_ hT
  · simpa only [rpow_one] using prod_le_one ha hb hc hc'
  · simpa only [skewMoment,moment,rpow_one] using hM

end Shannon.Complete.Trial
