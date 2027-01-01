module

public import Shannon.ParityStep
public import Shannon.RegionTensor

@[expose] public section

/-!
# Passing from two boards to their disjoint union
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask} {r : ℝ}

def joinable (D : Board) (J L : Mask) (x : Word × Word) :=
  ∃ i j, part D J i x.1 ∧ part D L j x.2 ∧
    ((i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2))

lemma weight_pos (D : Board) (J : Mask) (x : Word) : 0 < (arena D J).w x := by
  refine Finset.prod_pos fun i _ => ?_
  unfold Site.mass
  split
  · exact zero_lt_one
  · exact (D i).pos

private def patch (J : Mask) (x : Word × Word) : Word :=
  fun i => if i ∈ J then x.1 i else x.2 i

private lemma patch_masks (h : Disjoint J L) (x : Word × Word) :
    mask (J ∪ L) (patch J x) = mask J x.1 ∪ mask L x.2 := by
  ext i
  rw [mask, Finset.mem_filter]
  by_cases hi : i ∈ J
  · simp [mask, patch, hi, Finset.disjoint_left.mp h hi]
  simp [mask, patch, hi]

private lemma patch_part (h : Disjoint J L) {x : Word × Word} (hx : joinable D J L x) :
    part D (J ∪ L) 2 (patch J x) := by
  obtain ⟨i, j, a, b, e⟩ := hx
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases hk' : k ∈ J
    · simp only [patch, ite_eq_left hk'] at hk ⊢
      exact ⟨Finset.mem_union_left _ hk', (a.1 k hk).2⟩
    simp only [patch, ite_eq_right hk'] at hk ⊢
    exact ⟨Finset.mem_union_right _ (b.1 k hk).1, (b.1 k hk).2⟩
  · rw [patch_masks h]
    have dis : Disjoint (mask J x.1) (mask L x.2) :=
      h.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    rw [← a.2, ← b.2] at e
    generalize mask J x.1 = m, mask L x.2 = n at *
    by_cases hm : m = ∅
    · subst m
      simp [kind] at e ⊢
      exact e
    by_cases hn : n = ∅
    · subst n
      simp [kind] at e ⊢
      exact e
    rw [kind, ite_eq_right (show m ∪ n ≠ ∅ by simp [hm]), Finset.card_union_of_disjoint dis]
    simp only [kind, ite_eq_right hm, ite_eq_right hn] at e
    split_ifs at * <;> simp_all <;> omega

theorem stitch (h : Disjoint J L)
    (A : Has V (prod (arena D J) (arena D L)) (joinable D J L) r) :
    Price V D (J ∪ L) 2 r := by
  apply A.embed (patch J) (fun _ => patch_part h)
  · have outside : ∀ {M : Mask} {x : Word} {i}, part D M i x → ∀ k ∉ M, x k = 2 := by
      intro M x i a k hk
      by_contra hn
      exact hk (a.1 _ hn).1
    rintro x y z ⟨_, _, a, b, _⟩ ⟨_, _, c, d, _⟩ ⟨_, _, e, f, _⟩ t
    constructor
    · intro k
      by_cases hk : k ∈ J
      · simpa only [patch, ite_eq_left hk] using t k
      rw [outside c k hk, outside e k hk, ← outside a k hk]
      exact refl D J _ k
    · intro k
      by_cases hk : k ∈ J
      · have hn := Finset.disjoint_left.mp h hk
        rw [outside d k hn, outside f k hn, ← outside b k hn]
        exact refl D L _ k
      simpa only [patch, ite_eq_right hk] using t k
  · intro x _
    simp only [prod, arena, Finset.prod_union h]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by rw [patch, ite_eq_left hi]
    · exact Finset.prod_congr rfl fun i hi =>
        by rw [patch, ite_eq_right (Finset.disjoint_right.mp h hi)]

end Shannon.Parity
