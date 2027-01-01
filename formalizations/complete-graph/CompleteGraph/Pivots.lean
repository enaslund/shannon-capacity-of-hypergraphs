module

public import CompleteGraph.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-!
# A weighted bound for a family of functions

At a point x retain the highest price at which the functions still
span the point mass at x. Hall's theorem assigns distinct generators
to the positive point prices. A separating linear functional kills
everything strictly above the assigned threshold.

For a test supported at just one entry of a code these functionals
replace the usual diagonal slice-rank argument.
-/

noncomputable section
namespace Shannon.Complete

open Submodule Module Finset

variable {R α ι : Type} [Field R]

/-- A finite collection of functions with nonnegative prices. -/
structure ListPrice (R α : Type) where
  Index : Type
  [finite : Fintype Index]
  vec : Index → α → R
  price : Index → ℝ
  nonneg : ∀ j, 0 ≤ price j

attribute [instance] ListPrice.finite

namespace ListPrice

variable (B : ListPrice R α)

def cost : ℝ := ∑ j, B.price j

omit [Field R] in
lemma cost_nonneg : 0 ≤ B.cost := sum_nonneg fun j _ => B.nonneg j

/-- The functions available at a given threshold form a subspace. -/
def space (a : ℝ) : Submodule R (α → R) :=
  span R (Set.range fun j : {j // a ≤ B.price j} => B.vec j)

lemma mem {a : ℝ} {j : B.Index} (h : a ≤ B.price j) : B.vec j ∈ B.space a :=
  subset_span ⟨⟨j,h⟩,rfl⟩

lemma antitone {a b : ℝ} (h : a ≤ b) : B.space b ≤ B.space a := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact B.mem (h.trans j.property)

variable [Fintype ι]

/-- A pivot certificate for one list on a finite domain. -/
structure Pivots (A : ListPrice R ι) where
  pay : ι → ℝ
  nonneg : ∀ x, 0 ≤ pay x
  total : ∑ x, pay x ≤ A.cost
  dual : ι → (ι → R) →ₗ[R] R
  sees : ∀ x, dual x (Pi.basisFun R ι x) ≠ 0
  limit : ∀ x j, dual x (A.vec j) ≠ 0 → A.price j ≤ pay x

variable (A : ListPrice R ι)

theorem threshold (x : ι) :
    ∃ (a : ℝ) (L : (ι → R) →ₗ[R] R), 0 ≤ a ∧
      (0 < a → Pi.basisFun R ι x ∈ A.space a) ∧
      L (Pi.basisFun R ι x) ≠ 0 ∧ ∀ j, L (A.vec j) ≠ 0 → A.price j ≤ a := by
  classical
  let v := Pi.basisFun R ι x
  let s := insert 0 ((univ.image A.price).filter fun a => v ∈ A.space a)
  obtain ⟨a,ha,top⟩ := s.exists_max_image id ⟨0,mem_insert_self _ _⟩
  have hn : 0 ≤ a := top 0 (mem_insert_self _ _)
  have he : 0 < a → v ∈ A.space a := by
    intro h
    exact (mem_filter.mp ((mem_insert.mp ha).resolve_left h.ne')).2
  let U := span R (Set.range fun j : {j // a < A.price j} => A.vec j)
  have no : v ∉ U := by
    intro hv
    let t := univ.filter fun j => a < A.price j
    have ht : t.Nonempty := by
      by_contra h
      have hemp : (Set.range fun j : {j // a < A.price j} => A.vec j) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨j,rfl⟩
        exact h ⟨j,mem_filter.mpr ⟨mem_univ _,j.property⟩⟩
      simp [U,hemp,v] at hv
    obtain ⟨j,hj,hmin⟩ := t.exists_min_image A.price ht
    have inc : U ≤ A.space (A.price j) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact A.mem (hmin i (mem_filter.mpr ⟨mem_univ _,i.property⟩))
    exact (mem_filter.mp hj).2.not_ge (top (A.price j) (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,inc hv⟩)))
  obtain ⟨L,hL,hU⟩ := exists_le_ker_of_notMem no
  refine ⟨a,L,hn,he,hL,fun j h => le_of_not_gt fun hg => h ?_⟩
  exact LinearMap.mem_ker.mp (hU (subset_span ⟨⟨j,hg⟩,rfl⟩))

theorem total_le {p : ι → ℝ} (hn : ∀ x, 0 ≤ p x)
    (hp : ∀ x, 0 < p x → Pi.basisFun R ι x ∈ A.space (p x)) :
    ∑ x, p x ≤ A.cost := by
  classical
  let X := {x // 0 < p x}
  let t (x : X) := univ.filter fun j => p x ≤ A.price j
  have hall (s : Finset X) : s.card ≤ (s.biUnion t).card := by
    let v (x : s) := Pi.basisFun R ι x.val.val
    let u (j : s.biUnion t) := A.vec j
    have hv : LinearIndependent R v := (Pi.basisFun R ι).linearIndependent.comp
      (fun x : s => x.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
    have inc : span R (Set.range v) ≤ span R (Set.range u) := by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      have hsub : A.space (p x.val) ≤ span R (Set.range u) := by
        apply span_mono
        rintro _ ⟨j,rfl⟩
        exact ⟨⟨j,mem_biUnion.mpr ⟨x.val,x.property,
          mem_filter.mpr ⟨mem_univ _,j.property⟩⟩⟩,rfl⟩
      exact hsub (hp _ x.val.property)
    have h := (Submodule.finrank_mono inc).trans (finrank_range_le_card u)
    rw [finrank_span_eq_card hv,Fintype.card_coe,Fintype.card_coe] at h
    exact h
  obtain ⟨f,hf,het⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  calc
    ∑ x, p x = ∑ x ∈ univ.filter (fun x => 0 < p x), p x := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx h => ?_
      exact (le_of_not_gt fun hg => h (mem_filter.mpr ⟨hx,hg⟩)).antisymm (hn x)
    _ = ∑ x : X, p x := sum_subtype _ (by simp) _
    _ ≤ ∑ x : X, A.price (f x) := sum_le_sum fun x _ => (mem_filter.mp (het x)).2
    _ = ∑ j ∈ univ.image f, A.price j := (sum_image hf.injOn).symm
    _ ≤ A.cost := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => A.nonneg j

def pivots : A.Pivots := by
  choose p D hn he hd hb using A.threshold
  exact ⟨p,hn,A.total_le hn he,D,hd,hb⟩

end ListPrice
end Shannon.Complete
