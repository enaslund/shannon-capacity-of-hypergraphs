module

public import CompleteGraph.Tests

@[expose] public section

/-!
# Finite weighted sums for the three-slot bound

A marginal inequality is stated against arbitrary nonnegative functions.
It passes to independent products by expanding one point indicator per
coordinate. No probabilistic limit is needed.
-/

noncomputable section
namespace Shannon.Complete.Trial
open Finset ListPrice

variable {Ω Q α : Type} [Fintype Ω] [Fintype Q]

def Marginal (p : Ω → ℝ) (f : Ω → Q) (q : Q → ℝ) : Prop :=
  ∀ g : Q → ℝ, (∀ x, 0 ≤ g x) → ∑ i, p i * g (f i) ≤ ∑ x, q x * g x

/-- Weights from independent trials in each coordinate. -/
def joint {d : ℕ} (p : Fin d → α → ℝ) (u : Fin d → α) := ∏ i, p i (u i)

theorem joint_nonneg {d : ℕ} (p : Fin d → α → ℝ) (hp : ∀ i x, 0 ≤ p i x)
    (u : Fin d → α) : 0 ≤ joint p u :=
  prod_nonneg fun i _ => hp i _

theorem joint_sum {d : ℕ} (p : Fin d → Ω → ℝ) :
    ∑ u, joint p u = ∏ i, ∑ x, p i x := (Fintype.prod_sum p).symm

theorem joint_const (d : ℕ) (p : Ω → ℝ) :
    ∑ u, joint (fun _ : Fin d => p) u = (∑ x, p x)^d := by
  rw [joint_sum,prod_const,card_univ,Fintype.card_fin]

variable {p : Ω → ℝ} {f : Ω → Q} {q : Q → ℝ}

theorem Marginal.point [DecidableEq Q] (h : Marginal p f q) (x : Q) :
    (∑ i, if f i = x then p i else 0) ≤ q x := by
  have H := h (fun y => if y = x then 1 else 0) (by intro y; split <;> norm_num)
  simpa [mul_ite] using H

theorem of_point [DecidableEq Q] (h : ∀ x : Q, (∑ i, if f i = x then p i else 0) ≤ q x) :
    Marginal p f q := by
  intro g hg
  have H := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_right (h x) (hg x)
  simp_rw [sum_mul, ite_mul, zero_mul] at H
  rw [sum_comm] at H
  simpa using H

theorem Marginal.power {d : ℕ} {p : Fin d → Ω → ℝ} {f : Fin d → Ω → Q}
    {q : Fin d → Q → ℝ} (h : ∀ i, Marginal (p i) (f i) (q i)) (hp : ∀ i x, 0 ≤ p i x) :
    Marginal (joint p) (fun u i => f i (u i)) (joint q) := by
  classical
  apply of_point
  intro x
  have he (u : Fin d → Ω) :
      (if (fun i => f i (u i)) = x then joint p u else 0) =
        ∏ i, if f i (u i) = x i then p i (u i) else 0 := by
    simp [funext_iff,joint,prod_ite_zero]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i a => if f i a = x i then p i a else 0)]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => ?_) (fun i _ => (h i).point _)
  split
  · exact hp _ _
  · exact le_rfl

theorem pow_sum {d : ℕ} (p : Ω → ℝ) (C : Ω → ℝ) :
    ∑ u : Fin d → Ω, joint (fun _ => p) u * ∏ i, C (u i) = (∑ a, p a * C a)^d := by
  simp only [joint, ← prod_mul_distrib,Fintype.sum_pow]

variable {R : Type} [Field R] {n : ℕ}

/-- One slot of a local experiment. The measure ref bounds the law of
the observed question after division by the factor D. -/
structure Slot (R : Type) [Field R] (n : ℕ) (p : Ω → ℝ) (Q : Type) [Fintype Q] where
  ask : Fin n → Ω → Q
  list : Q → ListPrice R (Fin n)
  D : Ω → ℝ
  Dpos : ∀ i, 0 < D i
  ref : Q → ℝ
  ref_nonneg : ∀ q, 0 ≤ ref q
  projection : ∀ x, Marginal (fun i => p i / D i) (ask x) ref

namespace Slot

variable (S : Slot R n p Q) {ι : Type} [Fintype ι] {d : ℕ} (w : ι → Fin d → Fin n)

def cost : ℝ := ∑ q, S.ref q * (S.list q).cost

lemma nonneg : 0 ≤ S.cost :=
  sum_nonneg fun q _ => mul_nonneg (S.ref_nonneg _) (S.list q).cost_nonneg

def observe (x : ι) (u : Fin d → Ω) (i : Fin d) := S.ask (w x i) (u i)

def charge (x : ι) (u : Fin d → Ω) :=
  (words (fun i => S.list (S.observe w x u i)) w).pivots.pay x

lemma charge_nonneg (x : ι) (u : Fin d → Ω) : 0 ≤ S.charge w x u := Pivots.nonneg _ _

def denom (u : Fin d → Ω) := ∏ i, S.D (u i)

lemma denom_pos (u : Fin d → Ω) : 0 < S.denom u :=
  prod_pos fun _ _ => S.Dpos _

lemma total (hp : ∀ a, 0 ≤ p a) :
    ∑ x, ∑ u : Fin d → Ω, joint (fun _ => p) u * (S.charge w x u / S.denom u) ≤ S.cost^d := by
  let money (q : Fin d → Q) (x : ι) := (words (fun i => S.list (q i)) w).pivots.pay x
  have h (x : ι) :
      ∑ u : Fin d → Ω, joint (fun _ => p) u * (S.charge w x u / S.denom u) ≤
        ∑ q : Fin d → Q, joint (fun _ => S.ref) q * money q x := by
    have hm : Marginal (joint (fun _ : Fin d => fun i => p i / S.D i))
        (S.observe w x) (joint (fun _ => S.ref)) :=
      Marginal.power (f := fun i => S.ask (w x i)) (fun i => S.projection _)
        (fun _ a => div_nonneg (hp a) (S.Dpos _).le)
    refine le_trans ?_ (hm (fun q => money q x) (fun _ => Pivots.nonneg _ _))
    apply le_of_eq
    refine sum_congr rfl fun u _ => ?_
    simp only [money,charge,denom,joint,prod_div_distrib]
    ring
  refine le_trans (sum_le_sum fun x _ => h x) ?_
  rw [sum_comm]
  unfold cost
  rw [← pow_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (joint_nonneg _ (fun _ a => S.ref_nonneg a) q)
  exact (words (fun i => S.list (q i)) w).pivots.total.trans_eq (cost_words _ _)

end Slot
end Shannon.Complete.Trial
