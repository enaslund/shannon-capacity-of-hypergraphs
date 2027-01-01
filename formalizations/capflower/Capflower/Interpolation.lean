module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

/-!
# Two disjoint interpolation sets

Suppose that the rows of a matrix are indexed by a set of more than twice
its number of columns. Take a row basis, then a basis among the remaining
rows. A row outside both bases has two expressions with disjoint supports.
Subtracting each expression gives two annihilators that overlap only there.
-/

namespace Shannon.Capflower
open Finset Submodule

variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K] (v : ι → κ → K)

omit [Fintype κ] in
private lemma annihilator {b : Set ι} {i : ι} (hi : i ∉ b)
    (h : v i ∈ span K (v '' b)) :
    ∃ f : ι → K, (∀ k, ∑ j, f j * v j k = 0) ∧ f i = 1 ∧
      ∀ j, j ≠ i → j ∉ b → f j = 0 := by
  classical
  obtain ⟨a,ha⟩ := (Fintype.mem_span_image_iff_exists_fun K).mp h
  let g : ι → K := fun j => if h : j ∈ b then a ⟨j,h⟩ else 0
  have eq (k : κ) : ∑ j, g j * v j k = v i k := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ b)]
    have e := congrFun ha k
    have h0 (j : {j // j ∉ b}) : g j = 0 := dite_eq_right j.property
    simp only [h0, zero_mul, sum_const_zero, add_zero]
    simpa [g, Finset.sum_apply] using e
  refine ⟨fun j => (if j = i then 1 else 0) - g j, ?_, by simp [g,hi], ?_⟩
  · intro k
    simp [sub_mul, sum_sub_distrib, eq, ite_mul]
  · intro j ne hj
    simp [g,ne,hj]

theorem two_annihilators (h : 2 * Fintype.card κ < Fintype.card ι) :
    ∃ (f g : ι → K), (∀ k, ∑ j, f j * v j k = 0) ∧ (∀ k, ∑ j, g j * v j k = 0) ∧
      ∑ j, f j * f j * g j = 1 := by
  classical
  have small (b : Set ι) (hb : LinearIndepOn K v b) : Fintype.card b ≤ Fintype.card κ := by
    rw [← Module.finrank_pi K (ι := κ)]
    exact LinearIndependent.fintype_card_le_finrank hb
  obtain ⟨b,_,_,hb,lb⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset Set.univ)
  obtain ⟨c,hc,_,hc',lc⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K v) (Set.empty_subset bᶜ)
  obtain ⟨i,ib,ic⟩ : ∃ i, i ∉ b ∧ i ∉ c := by
    by_contra! none
    have count : Fintype.card {i // i ∉ b} ≤ Fintype.card c :=
      Fintype.card_le_of_injective (fun i => ⟨i.1,none _ i.2⟩) fun _ _ e =>
        Subtype.ext (congrArg (fun j : c => j.val) e)
    rw [Fintype.card_subtype_compl] at count
    change Fintype.card ι - Fintype.card b ≤ Fintype.card c at count
    have sb := small b lb
    have := small c lc
    omega
  obtain ⟨f,hf,fi,f0⟩ := annihilator v ib (hb (Set.mem_image_of_mem v (Set.mem_univ i)))
  obtain ⟨g,hg,gi,g0⟩ := annihilator v ic (hc' (Set.mem_image_of_mem v ib))
  refine ⟨f,g,hf,hg,?_⟩
  rw [sum_eq_single i]
  · simp [fi,gi]
  · intro j _ ne
    by_cases h : j ∈ b
    · rw [g0 j ne (fun hj => hc hj h),mul_zero]
    · rw [f0 j ne h,zero_mul,zero_mul]
  · simp

end Shannon.Capflower
