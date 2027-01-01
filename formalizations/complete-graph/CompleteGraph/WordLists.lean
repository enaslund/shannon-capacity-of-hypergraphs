module

public import CompleteGraph.Pivots

@[expose] public section

/-!
# Products of priced lists and contractions of finite sums
-/

noncomputable section
namespace Shannon.Complete.ListPrice

open Finset Submodule

variable {R α ι : Type} [Field R] {d : ℕ}

variable (B : Fin d → ListPrice R α) (w : ι → Fin d → α)

/-- Pointwise products, restricted to the given words. -/
def words : ListPrice R ι where
  Index := ∀ i, (B i).Index
  vec u x := ∏ i, (B i).vec (u i) (w x i)
  price u := ∏ i, (B i).price (u i)
  nonneg _ := prod_nonneg fun i _ => (B i).nonneg _

theorem cost_words : (words B w).cost = ∏ i, (B i).cost :=
  (Fintype.prod_sum fun i => (B i).price).symm

variable {B w}

theorem space_words {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    {f : Fin d → α → R} (hf : ∀ i, f i ∈ (B i).space (a i)) :
    (fun x => ∏ i, f i (w x i)) ∈ (words B w).space (∏ i, a i) := by
  classical
  let J (i : Fin d) := {j // a i ≤ (B i).price j}
  have h (i : Fin d) : ∃ c : J i → R, ∑ j, c j • (B i).vec j = f i :=
    (mem_span_range_iff_exists_fun R).mp (hf i)
  choose c hc using h
  let u (p : ∀ i, J i) : (words B w).Index := fun i => (p i).val
  have e : (fun x => ∏ i, f i (w x i)) =
      ∑ p : ∀ i, J i, (∏ i, c i (p i)) • (words B w).vec (u p) := by
    funext x
    have hf' (i : Fin d) : f i (w x i) =
        ∑ j : J i, c i j * (B i).vec j (w x i) := by
      rw [← hc i,Finset.sum_apply]
      rfl
    simp_rw [hf']
    rw [Fintype.prod_sum,Finset.sum_apply]
    exact sum_congr rfl fun p _ => prod_mul_distrib
  rw [e]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  apply mem
  exact prod_le_prod₀ (fun i _ => ha i) (fun i _ => (p i).property)

theorem Pivots.le_pay [Fintype ι] {A : ListPrice R ι} (P : Pivots A)
    {x : ι} {a : ℝ} {f : ι → R} (hf : f ∈ A.space a) (h : P.dual x f ≠ 0) : a ≤ P.pay x := by
  by_contra! hg
  have sub : A.space a ≤ (P.dual x).ker := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (by_contra fun ne =>
      (hg.trans_le j.property).not_ge (P.limit x j ne))
  exact h (LinearMap.mem_ker.mp (sub hf))

variable {J : Type} [Fintype J]

private lemma contract (L : (ι → R) →ₗ[R] R) (f : J → ι → R) (a : J → R) :
    L (fun x => ∑ j, a j * f j x) = ∑ j, a j * L (f j) := by
  have e : (fun x => ∑ j, a j * f j x) = ∑ j, a j • f j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [e,map_sum]
  exact sum_congr rfl fun j _ => L.map_smul _ _

private lemma factor (L : (ι → R) →ₗ[R] R) (f : ι → R) (a : R) :
    L (fun x => a * f x) = a * L f := L.map_smul _ _

theorem contract_two (L M : (ι → R) →ₗ[R] R) (f g : J → ι → R) (v : ι → R)
    (hL : L v ≠ 0) (hM : M v ≠ 0)
    (h : ∀ x y, ∑ j, f j x * g j y = v x * v y) :
    ∃ j, L (f j) ≠ 0 ∧ M (g j) ≠ 0 := by
  have hy (x : ι) : ∑ j, f j x * M (g j) = v x * M v := by
    rw [← contract M g (fun j => f j x),← factor M v]
    exact congrArg M (funext (h x))
  have hz : ∑ j, M (g j) * L (f j) = M v * L v := by
    rw [← contract L f (fun j => M (g j)),← factor L v]
    apply congrArg L
    funext x
    simpa only [mul_comm] using hy x
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (hz.trans_ne (mul_ne_zero hM hL))
  exact ⟨j,(mul_ne_zero_iff.mp hj).symm⟩

theorem contract_three (L M N : (ι → R) →ₗ[R] R) (f g k : J → ι → R) (v : ι → R)
    (hL : L v ≠ 0) (hM : M v ≠ 0) (hN : N v ≠ 0)
    (h : ∀ x y z, ∑ j, f j x * g j y * k j z = v x * v y * v z) :
    ∃ j, L (f j) ≠ 0 ∧ M (g j) ≠ 0 ∧ N (k j) ≠ 0 := by
  have hz (x y : ι) : ∑ j, f j x * g j y * N (k j) = v x * v y * N v := by
    rw [← contract N k (fun j => f j x * g j y), ← factor N v]
    exact congrArg N (funext (h x y))
  let g' (j : J) := (N (k j) / N v) • g j
  have he (x y : ι) : ∑ j, f j x * g' j y = v x * v y := by
    apply (mul_left_inj' hN).mp
    rw [sum_mul,← hz x y]
    apply sum_congr rfl
    intro j _
    simp only [g',Pi.smul_apply,smul_eq_mul]
    field_simp
  obtain ⟨j,hf,hg⟩ := contract_two L M f g' v hL hM he
  unfold g' at hg
  rw [map_smul,smul_eq_mul] at hg
  exact ⟨j,hf,(mul_ne_zero_iff.mp hg).2,
    fun e => (mul_ne_zero_iff.mp hg).1 (by rw [e,zero_div])⟩

end Shannon.Complete.ListPrice
