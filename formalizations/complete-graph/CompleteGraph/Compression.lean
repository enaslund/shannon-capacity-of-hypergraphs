module

public import CompleteGraph.Tests
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Compressing a list with two prices

Keep a basis for the high functions at unit price and complete it
inside the supported letters at price t. In particular the savings
apply even when some directions are absent.
-/

noncomputable section
namespace Shannon.Complete.ListPrice
open Module Submodule Finset

variable {α R : Type} [Field R] [Fintype α]

private theorem basis_le (U V : Submodule R (α → R))
    (h : ∀ i, (finBasis R U i).val ∈ V) : U ≤ V := by
  have he : span R (Set.range fun i => (finBasis R U i).val) = U := by
    change span R (Set.range (U.subtype ∘ (finBasis R U))) = U
    rw [Set.range_comp,← map_span,Basis.span_eq,map_subtype_top]
  rw [← he]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

/-- The cost of a flag of two subspaces. -/
theorem flag (U V : Submodule R (α → R)) (hu : U ≤ V)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B : ListPrice R α, U ≤ B.space 1 ∧ V ≤ B.space t ∧
      B.cost = (finrank R U : ℝ)*(1-t) + (finrank R V : ℝ)*t := by
  obtain ⟨Z,hZ⟩ := U.exists_isCompl
  let W := Z ⊓ V
  have huW : U ⊔ W = V := by
    unfold W
    rw [← sup_inf_assoc_of_le _ hu,hZ.sup_eq_top,top_inf_eq]
  have hd : Disjoint U W := hZ.disjoint.mono_right inf_le_left
  have he : (finrank R V : ℝ) = finrank R U + (finrank R W : ℝ) := by
    have h := U.finrank_sup_add_finrank_inf_eq W
    rw [huW,hd.eq_bot,finrank_bot,add_zero] at h
    exact_mod_cast h
  let B : ListPrice R α := {
    Index := Fin (finrank R U) ⊕ Fin (finrank R W)
    vec := Sum.elim (fun j => (finBasis R U j).val) (fun j => (finBasis R W j).val)
    price := Sum.elim (fun _ => 1) (fun _ => t)
    nonneg := by rintro (j|j); exact zero_le_one; exact ht }
  have hi : U ≤ B.space 1 := basis_le _ _ fun i => B.mem (j := Sum.inl i) le_rfl
  have lo : W ≤ B.space t := basis_le _ _ fun i => B.mem (j := Sum.inr i) le_rfl
  refine ⟨B,hi,huW ▸ sup_le (hi.trans (B.antitone ht1)) lo,?_⟩
  simp [cost,B,Fintype.sum_sum_type,he]
  ring

def point (R : Type) [Field R] {n : ℕ} (x i : Fin n) : R :=
  if i = x then 1 else 0

variable {n : ℕ}

/-- A coordinate function of a column vanishes on all inactive letters. -/
private lemma supported {s : Finset (Fin n)} {f : Fin n → R}
    (hf : ∀ x ∉ s, f x = 0) :
    f ∈ span R (Set.range fun j : s => point R j.val) := by
  apply (mem_span_range_iff_exists_fun R).mpr
  refine ⟨fun j => f j, ?_⟩
  ext i
  rw [Finset.sum_apply,← Finset.sum_subtype s (fun _ => Iff.rfl) (fun j => (f j • point R j) i)]
  by_cases h : i ∈ s
  · simp [point,h]
  · simp [point,h,hf i h]

theorem compress (s : Finset (Fin n)) {d : ℕ} (v : Fin d → Fin n → R)
    (hv : ∀ j x, x ∉ s → v j x = 0) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ B : ListPrice R (Fin n), (∀ j, v j ∈ B.space 1) ∧
      (∀ j ∈ s, point R j ∈ B.space t) ∧ B.cost ≤ d*(1-t) + (s.card:ℝ)*t := by
  let U := span R (Set.range v)
  let V := span R (Set.range fun j : s => point R j.val)
  have hu : U ≤ V := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact supported (hv i)
  obtain ⟨B,hU,hV,hc⟩ := flag U V hu ht ht1
  refine ⟨B,fun j => hU (subset_span ⟨j,rfl⟩),
    fun j hj => hV (subset_span ⟨⟨j,hj⟩,rfl⟩),?_⟩
  have h1 : finrank R U ≤ d := (finrank_range_le_card v).trans_eq (Fintype.card_fin d)
  have h2 : finrank R V ≤ s.card := (finrank_range_le_card
    (fun j : s => point R j.val)).trans_eq (Fintype.card_coe s)
  rw [hc]
  gcongr

end Shannon.Complete.ListPrice
