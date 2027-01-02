module

public import Shannon.Fixed.Coefficients
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-! # Ordered elimination

Outside a short list of pivot positions a vector is a combination of
earlier vectors. Putting coefficient one at the chosen position gives
a relation with controlled support.
-/

namespace Shannon.Dyad
open Finset

variable {ι δ L : Type} [Fintype ι] [LinearOrder L] (v : ι → δ → F) (r : ι → L)

def Ready (A : Finset ι) (i : ι) :=
  ∃ d : ι → F, d i = 1 ∧ (∀ j, d j ≠ 0 → j ∈ A ∧ r j ≤ r i) ∧
    ∀ k, ∑ j, d j * v j k = 0

private lemma from_span {A S : Finset ι} {i : ι} (hi : i ∈ A) (hs : i ∉ S)
    (h : S ⊆ A) (hr : ∀ j ∈ S, r j ≤ r i) (hv : v i ∈ Submodule.span F (v '' ↑S)) :
    Ready v r A i := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun F).mp hv
  let w := fun j => if hj : j ∈ S then c ⟨j,hj⟩ else 0
  refine ⟨fun j => (if j = i then 1 else 0) - w j,by simp [w,hs],?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j; exact ⟨hi,le_rfl⟩
    have h' : j ∈ S := by by_contra hn; simp [e,w,hn] at hj
    exact ⟨h h',hr j h'⟩
  intro k
  have he : ∑ j, w j * v j k = v i k := by
    rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [w,hj]),
      sum_subtype S (p := (· ∈ S)) (F := inferInstance) (fun _ => Iff.rfl)]
    simpa [Finset.sum_apply,w] using congrFun hc k
  simp [sub_mul,sum_sub_distrib,ite_mul,he]

private theorem greedy (A : Finset ι) :
    ∃ S ⊆ A, LinearIndepOn F v ↑S ∧ ∀ i ∈ A, i ∉ S → Ready v r A i := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ha
    · exact ⟨∅,le_rfl,by simp,by simp⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image A r ha
    obtain ⟨S,hs,hl,hh⟩ := ih _ (erase_ssubset hi)
    have ht := hs.trans (erase_subset i A)
    have step (j) (hj : j ∈ A) (he : j ≠ i) (h : j ∉ S) : Ready v r A j := by
      obtain ⟨d,hd,hb,hv⟩ := hh j (mem_erase.mpr ⟨he,hj⟩) h
      exact ⟨d,hd,fun t h => ⟨(erase_subset i A) (hb t h).1,(hb t h).2⟩,hv⟩
    by_cases e : v i ∈ Submodule.span F (v '' ↑S)
    · refine ⟨S,ht,hl,fun j hj hu => ?_⟩
      rcases eq_or_ne j i with rfl|hn
      · exact from_span v r hi hu ht (fun t h => hm t (ht h)) e
      exact step j hj hn hu
    refine ⟨insert i S,insert_subset hi ht,by simpa using hl.insert e,?_⟩
    intro j hj hu
    rw [mem_insert,not_or] at hu
    exact step j hj hu.1 hu.2

theorem pivots [Fintype δ] (A : Finset ι) :
    ∃ S : Finset ι, S.card ≤ Fintype.card δ ∧
      ∀ i ∈ A, i ∉ S → Ready v r A i := by
  obtain ⟨S,_,h,hh⟩ := greedy v r A
  refine ⟨S,?_,hh⟩
  simpa only [Module.finrank_pi,Finset.coe_sort_coe,Fintype.card_coe] using
    LinearIndependent.fintype_card_le_finrank h

end Shannon.Dyad
