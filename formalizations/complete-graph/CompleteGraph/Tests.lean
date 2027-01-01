module

public import CompleteGraph.WordLists

@[expose] public section

/-!
# Two- and three-variable tests

For each anchor word the product of local tests is supported at a
single tuple on the code. A nonzero contraction picks out a single
term with all its factors visible to their respective functionals.
-/

noncomputable section
namespace Shannon.Complete.ListPrice
open Finset

variable {R ι : Type} [Field R] {n d : ℕ}

/-- A priced function on the letters. -/
structure Entry (B : ListPrice R (Fin n)) where
  f : Fin n → R
  p : ℝ
  nonneg : 0 ≤ p
  mem : f ∈ B.space p

structure PairTest (A B : ListPrice R (Fin n)) (z : Fin n) (t : ℝ) where
  J : Type
  [finite : Fintype J]
  l : J → Entry A
  r : J → Entry B
  price : ∀ j, t ≤ (l j).p * (r j).p
  diag : ∑ j, (l j).f z * (r j).f z = 1
  support : ∀ x y, ∑ j, (l j).f x * (r j).f y ≠ 0 → K n x y z

/-- The exponents account for unequal prices of the indicator in
the first two slots and the third. Both are one in the equal case. -/
structure TripleTest (A B C : ListPrice R (Fin n)) (z : Fin n) (t a b : ℝ) where
  J : Type
  [finite : Fintype J]
  l : J → Entry A
  m : J → Entry B
  r : J → Entry C
  price : ∀ j, t ≤ (l j).p ^ a * (m j).p ^ a * (r j).p ^ b
  diag : ∑ j, (l j).f z * (m j).f z * (r j).f z = 1
  support : ∀ x y w, ∑ j, (l j).f x * (m j).f y * (r j).f w ≠ 0 → K n x y w
  anchor : ∀ x, ∑ j, (l j).f x * (m j).f x * (r j).f x ≠ 0 → x = z

attribute [instance] PairTest.finite TripleTest.finite

variable [Fintype ι] {w : ι → Fin d → Fin n} {A B C : Fin d → ListPrice R (Fin n)}

def eval (w : ι → Fin d → Fin n) (u : ∀ i, Entry (A i)) (x : ι) : R :=
  ∏ i, (u i).f (w x i)

theorem pay_eval (u : ∀ i, Entry (A i)) (x : ι)
    (h : (words A w).pivots.dual x (eval w u) ≠ 0) :
    ∏ i, (u i).p ≤ (words A w).pivots.pay x :=
  Pivots.le_pay _ (space_words (fun i => (u i).nonneg) (fun i => (u i).mem)) h

theorem pay_pair_at (hw : IsCode (K n) w) (x : ι)
    {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i)
    (test : ∀ i, PairTest (A i) (B i) (w x i) (t i)) :
    (∏ i, t i) ≤ (words A w).pivots.pay x * (words B w).pivots.pay x := by
  classical
  let u (j : ∀ i, (test i).J) (i : Fin d) := (test i).l (j i)
  let v (j : ∀ i, (test i).J) (i : Fin d) := (test i).r (j i)
  let e := Pi.basisFun R ι x
  have h (a b : ι) : ∑ j, eval w (u j) a * eval w (v j) b = e a * e b := by
    simp only [eval, u, v, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => ((test i).l j).f (w a i) * ((test i).r j).f (w b i))]
    by_cases hh : a = x ∧ b = x
    · obtain ⟨rfl,rfl⟩ := hh
      simp [PairTest.diag,e]
    · have zero : e a * e b = 0 := by
        simp [e,Pi.basisFun_apply,Pi.single_apply,mul_ite,← ite_and]
        tauto
      rw [zero]
      by_contra hne
      obtain ⟨hab,hbx⟩ := hw a b x fun i => (test i).support _ _
        (prod_ne_zero_iff.mp hne i (mem_univ _))
      exact hh ⟨hab.trans hbx,hbx⟩
  obtain ⟨j,hj,hk⟩ := contract_two _ _ _ _ _ ((words A w).pivots.sees x)
    ((words B w).pivots.sees x) h
  have h1 : ∏ i, t i ≤ ∏ i, (u j i).p * (v j i).p :=
    prod_le_prod₀ (fun i _ => ht i) (fun i _ => (test i).price _)
  rw [prod_mul_distrib] at h1
  exact h1.trans (mul_le_mul (pay_eval _ _ hj) (pay_eval _ _ hk)
    (prod_nonneg fun i _ => (v j i).nonneg) (Pivots.nonneg _ _))

theorem pay_pair (hw : IsCode (K n) w) (x : ι)
    (test : ∀ i, PairTest (A i) (B i) (w x i) 1) :
    1 ≤ (words A w).pivots.pay x * (words B w).pivots.pay x := by
  simpa only [prod_const_one] using pay_pair_at hw x (t := fun _ => 1)
    (fun _ => zero_le_one) test

theorem pay_triple_at (hw : IsCode (K n) w) (x : ι)
    {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (test : ∀ i, TripleTest (A i) (B i) (C i) (w x i) (t i) a b) :
    (∏ i, t i) ≤ (words A w).pivots.pay x ^ a * (words B w).pivots.pay x ^ a *
      (words C w).pivots.pay x ^ b := by
  classical
  let u (j : ∀ i, (test i).J) (i : Fin d) := (test i).l (j i)
  let v (j : ∀ i, (test i).J) (i : Fin d) := (test i).m (j i)
  let r (j : ∀ i, (test i).J) (i : Fin d) := (test i).r (j i)
  let e := Pi.basisFun R ι x
  have h (a b c : ι) :
      ∑ j, eval w (u j) a * eval w (v j) b * eval w (r j) c = e a * e b * e c := by
    simp only [eval, u, v, r, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i j => ((test i).l j).f (w a i) * ((test i).m j).f (w b i) * ((test i).r j).f (w c i))]
    by_cases hh : a = x ∧ b = x ∧ c = x
    · obtain ⟨rfl,rfl,rfl⟩ := hh
      simp [TripleTest.diag,e]
    · have zero : e a * e b * e c = 0 := by
        simp [e,Pi.basisFun_apply,Pi.single_apply,mul_ite,← ite_and]
        tauto
      rw [zero]
      by_contra hne
      obtain ⟨rfl,rfl⟩ := hw a b c fun i => (test i).support _ _ _
        (prod_ne_zero_iff.mp hne i (mem_univ _))
      have he : a = x := hw.injective Complete.diag (funext fun i =>
        (test i).anchor _ (prod_ne_zero_iff.mp hne i (mem_univ _)))
      exact hh ⟨he,he,he⟩
  obtain ⟨j,hj,hk,hl⟩ := contract_three _ _ _ _ _ _ _ ((words A w).pivots.sees x)
    ((words B w).pivots.sees x) ((words C w).pivots.sees x) h
  have h1 : ∏ i, t i ≤ ∏ i, (u j i).p ^ a * (v j i).p ^ a * (r j i).p ^ b :=
    prod_le_prod₀ (fun i _ => ht i) (fun i _ => (test i).price _)
  rw [prod_mul_distrib,prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun i _ => (u j i).nonneg),
    Real.finsetProd_rpow _ _ (fun i _ => (v j i).nonneg),
    Real.finsetProd_rpow _ _ (fun i _ => (r j i).nonneg)] at h1
  have n₁ := prod_nonneg (s := univ) (fun i _ => (u j i).nonneg)
  have n₂ := prod_nonneg (s := univ) (fun i _ => (v j i).nonneg)
  have n₃ := prod_nonneg (s := univ) (fun i _ => (r j i).nonneg)
  have l₁ := Real.rpow_le_rpow n₁ (pay_eval _ _ hj) ha
  have l₂ := Real.rpow_le_rpow n₂ (pay_eval _ _ hk) ha
  have l₃ := Real.rpow_le_rpow n₃ (pay_eval _ _ hl) hb
  have b₁ := Real.rpow_nonneg ((words A w).pivots.nonneg x) a
  have b₂ := Real.rpow_nonneg ((words B w).pivots.nonneg x) a
  exact h1.trans (mul_le_mul (mul_le_mul l₁ l₂ (Real.rpow_nonneg n₂ _) b₁)
    l₃ (Real.rpow_nonneg n₃ _) (mul_nonneg b₁ b₂))

theorem pay_triple (hw : IsCode (K n) w) (x : ι) {t : ℝ} (ht : 0 ≤ t)
    (test : ∀ i, TripleTest (A i) (B i) (C i) (w x i) t 1 1) :
    t^d ≤ (words A w).pivots.pay x * (words B w).pivots.pay x *
      (words C w).pivots.pay x := by
  simpa only [prod_const,card_univ,Fintype.card_fin,Real.rpow_one] using
    pay_triple_at hw x (t := fun _ => t) (fun _ => ht) zero_le_one zero_le_one test

end Shannon.Complete.ListPrice
