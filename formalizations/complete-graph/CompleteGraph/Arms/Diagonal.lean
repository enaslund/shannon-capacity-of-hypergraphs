module

public import CompleteGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# A diagonal of identity blocks

Contract the common list against a functional which kills the expensive
generators. Choosing a basis among the evaluation vectors lets us keep
coefficient one at every point outside the basis. Thus no assumption on
the size of the field is necessary. The remaining identity matrix factors
through the disjoint union of the expensive indices in the other lists.
-/

noncomputable section
namespace Shannon.Complete.Arms
open Finset Submodule Module

variable {R I J K L U : Type} [Field R]

theorem eliminate [Fintype I] [Fintype J] (f : J → I → R) :
    ∃ (s : Finset I) (D : (I → R) →ₗ[R] R), s.card ≤ Fintype.card J ∧
      (∀ j, D (f j) = 0) ∧ ∀ i ∉ s, D (Pi.basisFun R I i) = 1 := by
  classical
  let v : I → J → R := fun i j => f j i
  obtain ⟨T,a,ha,hs,hi⟩ := exists_linearIndependent' R v
  let _ := Fintype.ofInjective a ha
  have hm : ∑ i, v i ∈ span R (Set.range (v ∘ a)) := by
    rw [hs]
    exact Submodule.sum_mem _ fun i _ => subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun R).mp hm
  let D : (I → R) →ₗ[R] R :=
    (∑ i, LinearMap.proj i) - ∑ t, c t • LinearMap.proj (a t)
  refine ⟨univ.image a,D,?_,?_,?_⟩
  · rw [card_image_of_injective _ ha,card_univ,← finrank_pi R (ι := J)]
    exact hi.fintype_card_le_finrank
  · intro j
    have e := congrFun hc j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,v] at e
    simp [D,LinearMap.sum_apply,← e]
  · intro i h
    have hv (t) : a t ≠ i := fun e => h (mem_image.mpr ⟨t,mem_univ _,e⟩)
    simp [D,LinearMap.sum_apply,Pi.basisFun_apply,Pi.single_apply,hv]

variable [Fintype I] [Fintype J] [Fintype K]

theorem pairing [DecidableEq I] (g : J → I → R) (h : K → I → R) (u : J → K → R)
    (B : Finset J) (C : Finset K)
    (zero : ∀ j ∉ B, ∀ k ∉ C, u j k = 0)
    (eq : ∀ x y, ∑ j, ∑ k, g j x * u j k * h k y = if x = y then 1 else 0) :
    Fintype.card I ≤ B.card + C.card := by
  classical
  let P : Matrix I (B ⊕ C) R :=
    Matrix.of fun x => Sum.elim (fun j => g j.val x)
      (fun k => ∑ j ∈ Bᶜ, g j x * u j k.val)
  let Q : Matrix (B ⊕ C) I R :=
    Matrix.of (Sum.elim (fun j y => ∑ k, u j.val k * h k y) (fun k y => h k.val y))
  have e : P * Q = 1 := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_sum_type, Matrix.one_apply, ← eq x y]
    simp only [P,Q,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,sum_mul,mul_sum,← mul_assoc]
    rw [← sum_add_sum_compl B]
    congr 1
    · exact (sum_subtype B (by simp) (fun j => ∑ k, g j x * u j k * h k y)).symm
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_subtype C (by simp) (fun k => g j x * u j k * h k y)]
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    rw [zero j (mem_compl.mp hj) k hk,mul_zero,zero_mul]
  have le := (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)
  rwa [e, Matrix.rank_one,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at le

variable [Fintype L] [Fintype U] [DecidableEq I] [DecidableEq U]

/-- A slice in the common variable costs one whole identity block.
Each slice in either paired variable costs one scalar dimension. -/
theorem diagonal (f : L → I → R) (g : J → I × U → R) (h : K → I × U → R)
    (t : L → J → K → R) (A : Finset L) (B : Finset J) (C : Finset K)
    (zero : ∀ l ∉ A, ∀ j ∉ B, ∀ k ∉ C, t l j k = 0)
    (eq : ∀ x (y z : I × U), ∑ j, ∑ k, ∑ l, g j y * t l j k * h k z * f l x =
      if y = z ∧ x = y.1 then 1 else 0) :
    Fintype.card I * Fintype.card U ≤ A.card * Fintype.card U + (B.card + C.card) := by
  classical
  obtain ⟨s,D,small,kill,see⟩ := eliminate (fun l : A => f l.val)
  rw [Fintype.card_coe] at small
  let u (j : J) (k : K) := ∑ l, t l j k * D (f l)
  let r (y : ↥(sᶜ) × U) : I × U := (y.1.val,y.2)
  have nz : ∀ j ∉ B, ∀ k ∉ C, u j k = 0 := by
    intro j hj k hk
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : l ∈ A
    · exact mul_eq_zero_of_right _ (kill ⟨l,hl⟩)
    · rw [zero l hl j hj k hk,zero_mul]
  have d (y z : ↥(sᶜ) × U) :
      ∑ j, ∑ k, g j (r y) * u j k * h k (r z) = if y = z then 1 else 0 := by
    have inj : Function.Injective r := by
      rintro ⟨y,v⟩ ⟨z,w⟩ hv
      simp [r] at hv
      exact Prod.ext hv.1 hv.2
    have e : ∑ j, ∑ k, ∑ l, (g j (r y) * t l j k * h k (r z)) • f l =
        if y = z then Pi.basisFun R I y.1.val else 0 := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq,inj.eq_iff]
      by_cases hy : y = z
      · simp [hy,Pi.basisFun_apply,Pi.single_apply,r]
      · simp [hy]
    have hd := congrArg D e
    simp only [map_sum,map_smul,smul_eq_mul,apply_ite D,map_zero,
      see y.1.val (mem_compl.mp y.1.property)] at hd
    refine Eq.trans ?_ hd
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [u,mul_sum,sum_mul]
    exact sum_congr rfl fun l _ => by ring
  have bound := pairing (fun j => g j ∘ r) (fun k => h k ∘ r) u B C nz d
  rw [Fintype.card_prod,Fintype.card_coe,card_compl] at bound
  calc
    _ = (s.card + (Fintype.card I - s.card))*Fintype.card U :=
      by rw [Nat.add_sub_of_le (card_le_univ s)]
    _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_right _ small) bound

end Shannon.Complete.Arms
