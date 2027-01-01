module

public import CompleteGraph.CubeTable

@[expose] public section

/-!
# Three individually priced slots

The same six-term column test can assign its short, short and long
roles to the slots in any order. Record a lower bound on the weighted
sum of log prices for each term.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open ListPrice Trial Finset Real

variable {n d : ℕ} {x : Fin n} {a b c T : ℝ}

abbrev Menu (n : ℕ) := ListPrice E (Fin n)

structure Fit (A B C : Menu n) (x : Fin n) (a b c T : ℝ) where
  l : Fin 6 → Entry A
  m : Fin 6 → Entry B
  r : Fin 6 → Entry C
  paid : ∀ j, 0 < (l j).p ∧ 0 < (m j).p ∧ 0 < (r j).p ∧
    -T ≤ a*log (l j).p + b*log (m j).p + c*log (r j).p
  diag : ∑ j, (l j).f x * (m j).f x * (r j).f x = 1
  support : ∀ i j k, ∑ t, (l t).f i * (m t).f j * (r t).f k ≠ 0 → K n i j k
  anchor : ∀ i, ∑ t, (l t).f i * (m t).f i * (r t).f i ≠ 0 → i = x

namespace Fit
variable {A B C : Menu n} (f : Fit A B C x a b c T)

def swap : Fit B A C x b a c T where
  l := f.m
  m := f.l
  r := f.r
  paid j := by
    obtain ⟨p,q,r,h⟩ := f.paid j
    exact ⟨q,p,r,by rwa [add_comm (b*_)]⟩
  diag := by simp_rw [mul_comm ((f.m _).f _) ((f.l _).f _)]; exact f.diag
  support i j k h := by
    simp_rw [mul_comm ((f.m _).f _) ((f.l _).f _)] at h
    have u := f.support j i k h
    unfold K at *
    grind
  anchor i h := by
    simp_rw [mul_comm ((f.m _).f _) ((f.l _).f _)] at h
    exact f.anchor i h

def cycle : Fit B C A x b c a T where
  l := f.m
  m := f.r
  r := f.l
  paid j := by
    obtain ⟨p,q,r,h⟩ := f.paid j
    exact ⟨q,r,p,by linarith only [h]⟩
  diag := by
    simp_rw [mul_comm (_ * _) ((f.l _).f _),← mul_assoc]
    exact f.diag
  support i j k h := by
    simp_rw [mul_comm (_ * _) ((f.l _).f _),← mul_assoc] at h
    have u := f.support k i j h
    unfold K at *
    grind
  anchor i h := by
    simp_rw [mul_comm (_ * _) ((f.l _).f _),← mul_assoc] at h
    exact f.anchor i h

end Fit

variable {ι : Type} [Fintype ι] {w : ι → Fin d → Fin n}
    {A B C : Fin d → Menu n}

private lemma log_pay (u : ∀ i, Entry (A i)) (i : ι) (hu : ∀ j, 0 < (u j).p)
    (h : (words A w).pivots.dual i (eval w u) ≠ 0) :
    0 < (words A w).pivots.pay i ∧
      ∑ j, log (u j).p ≤ log ((words A w).pivots.pay i) := by
  have p := prod_pos (s := univ) fun j _ => hu j
  have q := pay_eval _ _ h
  exact ⟨p.trans_le q,by
    rw [← log_prod (fun j _ => (hu j).ne')]
    exact log_le_log p q⟩

/-- Contract the fitted product against the three pivot functionals. -/
theorem word_price (hw : IsCode (K n) w) (x : ι) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : ∀ i, Fit (A i) (B i) (C i) (w x i) a b c T) :
    0 < (words A w).pivots.pay x ∧ 0 < (words B w).pivots.pay x ∧
    0 < (words C w).pivots.pay x ∧
    -(d:ℝ)*T ≤ a*log ((words A w).pivots.pay x) + b*log ((words B w).pivots.pay x)
      + c*log ((words C w).pivots.pay x) := by
  classical
  let u (j : Fin d → Fin 6) (i) := (f i).l (j i)
  let v (j : Fin d → Fin 6) (i) := (f i).m (j i)
  let r (j : Fin d → Fin 6) (i) := (f i).r (j i)
  let e := Pi.basisFun E ι x
  have h (i j k : ι) :
      ∑ t, eval w (u t) i * eval w (v t) j * eval w (r t) k = e i * e j * e k := by
    simp only [eval,u,v,r,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun a z => ((f a).l z).f (w i a) *
      ((f a).m z).f (w j a) * ((f a).r z).f (w k a))]
    by_cases hh : i = x ∧ j = x ∧ k = x
    · obtain ⟨rfl,rfl,rfl⟩ := hh
      simp [Fit.diag,e]
    · have zero : e i * e j * e k = 0 := by
        simp [e,Pi.basisFun_apply,Pi.single_apply,mul_ite,← ite_and]
        tauto
      rw [zero]
      by_contra ne
      obtain ⟨rfl,rfl⟩ := hw i j k fun a => (f a).support _ _ _
        (prod_ne_zero_iff.mp ne a (mem_univ _))
      have eq : i = x := hw.injective Complete.diag (funext fun a =>
        (f a).anchor _ (prod_ne_zero_iff.mp ne a (mem_univ _)))
      exact hh ⟨eq,eq,eq⟩
  obtain ⟨j,hj,hk,hl⟩ := contract_three _ _ _ _ _ _ _ ((words A w).pivots.sees x)
    ((words B w).pivots.sees x) ((words C w).pivots.sees x) h
  have p (i) := (f i).paid (j i)
  obtain ⟨la,ma⟩ := log_pay (u j) x (fun i => (p i).1) hj
  obtain ⟨lb,mb⟩ := log_pay (v j) x (fun i => (p i).2.1) hk
  obtain ⟨lc,mc⟩ := log_pay (r j) x (fun i => (p i).2.2.1) hl
  refine ⟨la,lb,lc,?_⟩
  have g := sum_le_sum (s := univ) fun i _ => (p i).2.2.2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg,← neg_mul,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at g
  exact g.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ma ha)
    (mul_le_mul_of_nonneg_left mb hb)) (mul_le_mul_of_nonneg_left mc hc))

end Shannon.Complete.FiniteColumns
