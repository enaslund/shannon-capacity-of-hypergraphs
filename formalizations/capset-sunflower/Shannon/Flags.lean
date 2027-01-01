module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Shannon.Capacity

@[expose] public section

/-!
# Binary flags for words with one exceptional letter

The positions carrying a 1 span a coordinate subspace L. Adjoining
the axis of the exceptional letter gives a subspace U of dimension
one higher. We keep track of the pair L ≤ U when cutting by a
linear form.
-/

noncomputable section

namespace Shannon.Flags

abbrev F := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F V]

abbrev Space (V : Type*) [AddCommGroup V] [Module F V] := Submodule F V

/-- Adjoin one direction to a binary subspace. -/
def adjoin (T : Space V) (x : V) : Space V := T ⊔ F ∙ x

private lemma adjoin_le {T U : Space V} {x : V} (ht : T ≤ U) (hx : x ∈ U) :
    adjoin T x ≤ U := sup_le ht ((Submodule.span_singleton_le_iff_mem x U).mpr hx)

lemma rank [FiniteDimensional F V] {T : Space V} {x : V} (hx : x ∉ T) :
    Module.finrank F (adjoin T x) = Module.finrank F T + 1 := by
  have hn : x ≠ 0 := fun h ↦ hx (by rw [h]; exact T.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq T (F ∙ x)
  rw [(Submodule.disjoint_span_singleton_of_notMem hx).eq_bot, finrank_span_singleton hn] at h
  simpa [adjoin] using! h

section Words

variable {ι : Type*} [DecidableEq ι]

/-- The common subspace comes from the positions carrying a 1 in all
three words. Each extra direction is a single coordinate axis. -/
def coordinate (T : Finset ι) : Space (ι → F) where
  carrier := {v | ∀ i ∉ T, v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

def axis (i : ι) : ι → F := Pi.single i 1

theorem adjoin_axis (T : Finset ι) (i : ι) :
    adjoin (coordinate T) (axis i) = coordinate (insert i T) := by
  apply le_antisymm
  · apply adjoin_le
    · intro v hv j hj
      exact hv j (fun he ↦ hj (Finset.mem_insert_of_mem he))
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simp [axis, hj.1]
  · intro v hv
    refine Submodule.mem_sup.mpr ⟨v - v i • axis i, ?_, v i • axis i,
      Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, sub_add_cancel _ _⟩
    intro j hj
    by_cases h : j = i
    · simp [h, axis]
    · have he := hv j (by simp [h, hj])
      simp [axis, h, he]

private lemma axis_out {T : Finset ι} {i : ι} (h : i ∉ T) : axis i ∉ coordinate T := by
  intro hx
  have he := hx i h
  simp [axis] at he

variable [Fintype ι]

def ones (x : ι → Fin 3) : Finset ι := Finset.univ.filter (x · = 1)

private lemma card_split (x : ι → Fin 3) (T : Finset ι) {i j : ι} (ij : i ≠ j)
    (hi : i ∉ T) (hj : j ∉ T) (hs : ones x = T ∪ ({i, j} ∩ ones x)) :
    (ones x).card = T.card + (if x i = 1 then 1 else 0) + (if x j = 1 then 1 else 0) := by
  have h (a : ι) : a ∈ ones x ↔ x a = 1 := by simp [ones]
  rw [hs]
  split_ifs with h₁ h₂ h₂
  · have he : ({i, j} : Finset ι) ∩ ones x = {i, j} := by
      ext a
      by_cases e : a = i
      · simp [e, h, h₁]
      by_cases e' : a = j <;> simp [e, e', h, h₂]
    rw [he]
    simp [Finset.union_insert, hi, hj, ij]
  · have he : ({i, j} : Finset ι) ∩ ones x = {i} := by
      ext a
      by_cases e : a = i
      · simp [e, h, h₁]
      by_cases e' : a = j <;> simp [e, e', h, h₂, ij.symm]
    rw [he]
    simp [hi]
  · have he : ({i, j} : Finset ι) ∩ ones x = {j} := by
      ext a
      by_cases e : a = i
      · simp [e, h, h₁, ij]
      by_cases e' : a = j <;> simp [e, e', h, h₂]
    rw [he]
    simp [hj]
  · have he : ({i, j} : Finset ι) ∩ ones x = ∅ := by
      ext a
      by_cases e : a = i
      · simp [e, h, h₁]
      by_cases e' : a = j <;> simp [e, e', h, h₂]
    rw [he]
    simp

private lemma split_ones {w : ι → Fin 3} {i j : ι} {T : Finset ι}
    (hs : T ⊆ ones w) (h : ∀ l ∈ ones w, l ∉ T → l = i ∨ l = j) :
    ones w = T ∪ ({i, j} ∩ ones w) := by
  ext l
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun hl ↦ or_iff_not_imp_left.mpr fun hn ↦ ⟨h l hl hn, hl⟩,
    fun he ↦ he.elim (@hs l) And.right⟩

private lemma insert_ones {w : ι → Fin 3} {i j : ι} {T : Finset ι}
    (hs : ones w = T ∪ ({i, j} ∩ ones w)) (hi : w i = 1) (hj : w j ≠ 1) :
    ones w = insert i T := by
  rw [hs]
  ext l
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, ones,
    Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : l = i
  · simp [h, hi]
  by_cases h' : l = j
  · subst l
    simp [h, hj]
  simp [h, h']

/-- Recover the directed three-cycle, up to its orientation. Each word
has exactly one 2, and equal rank means equal numbers of ones. -/
theorem equal_rank {x y z : ι → Fin 3} {i j k : ι}
    (hx : ∀ l, x l = 2 ↔ l = i) (hy : ∀ l, y l = 2 ↔ l = j)
    (hz : ∀ l, z l = 2 ↔ l = k) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (line : ∀ l, C3 (x l) (y l) (z l))
    (hxy : (ones x).card = (ones y).card) (hyz : (ones y).card = (ones z).card) :
    ∃ T : Finset ι, i ∉ T ∧ j ∉ T ∧ k ∉ T ∧
      ((ones x = insert j T ∧ ones y = insert k T ∧ ones z = insert i T) ∨
       (ones x = insert k T ∧ ones y = insert i T ∧ ones z = insert j T)) := by
  let T := ones x ∩ ones y ∩ ones z
  have hi : i ∉ T := by simp [T, ones, (hx i).mpr rfl]
  have hj : j ∉ T := by simp [T, ones, (hy j).mpr rfl]
  have hk : k ∉ T := by simp [T, ones, (hz k).mpr rfl]
  have labels : ∀ a b c : Fin 3, C3 a b c →
      (a = b ∧ b = c) ∨
      ((a = 2 ∨ b = 2 ∨ c = 2) ∧ (a = 1 ∨ b = 1 ∨ c = 1) ∧
        (a ≠ 1 ∨ b ≠ 1) ∧ (b ≠ 1 ∨ c ≠ 1) ∧ (c ≠ 1 ∨ a ≠ 1)) := by
    unfold C3
    decide
  have outside (l : ι) (h : l ∉ T) : (x l = 1 ∨ y l = 1 ∨ z l = 1) →
      l = i ∨ l = j ∨ l = k := by
    simp only [T, ones, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at h
    rw [←hx, ←hy, ←hz]
    rcases labels _ _ _ (line l) with he | he
    · rw [he.1, he.2] at h ⊢
      tauto
    exact fun _ ↦ he.1
  have sx : ones x = T ∪ ({j, k} ∩ ones x) := by
    apply split_ones (Finset.inter_subset_left.trans Finset.inter_subset_left)
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hli : l ≠ i := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hs.symm.trans ((hx l).mpr h))
    exact (outside l hn (.inl hs)).resolve_left hli
  have sy : ones y = T ∪ ({k, i} ∩ ones y) := by
    apply split_ones (Finset.inter_subset_left.trans Finset.inter_subset_right)
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hlj : l ≠ j := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hs.symm.trans ((hy l).mpr h))
    have h := outside l hn (.inr (.inl hs))
    tauto
  have sz : ones z = T ∪ ({i, j} ∩ ones z) := by
    apply split_ones Finset.inter_subset_right
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hlk : l ≠ k := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hs.symm.trans ((hz l).mpr h))
    have h := outside l hn (.inr (.inr hs))
    tauto
  have a := labels _ _ _ (line i)
  have b := labels _ _ _ (line j)
  have c := labels _ _ _ (line k)
  simp [(hx i).mpr rfl, (hy i).not.mpr hij, (hz i).not.mpr hki.symm] at a
  simp [(hy j).mpr rfl, (hx j).not.mpr hij.symm, (hz j).not.mpr hjk] at b
  simp [(hz k).mpr rfl, (hy k).not.mpr hjk.symm, (hx k).not.mpr hki] at c
  have cx := card_split x T hjk hj hk sx
  have cy := card_split y T hki hk hi sy
  have cz := card_split z T hij hi hj sz
  refine ⟨T, hi, hj, hk, ?_⟩
  have h : (x j = 1 ∧ x k ≠ 1 ∧ y k = 1 ∧ y i ≠ 1 ∧ z i = 1 ∧ z j ≠ 1) ∨
      (x j ≠ 1 ∧ x k = 1 ∧ y k ≠ 1 ∧ y i = 1 ∧ z i ≠ 1 ∧ z j = 1) := by
    clear * - cx cy cz hxy hyz a b c
    split_ifs at cx cy cz <;> omega
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  · left
    exact ⟨insert_ones sx h₁ h₂, insert_ones sy h₃ h₄, insert_ones sz h₅ h₆⟩
  · right
    rw [Finset.pair_comm] at sx sy sz
    exact ⟨insert_ones sx h₂ h₁, insert_ones sy h₄ h₃, insert_ones sz h₆ h₅⟩

theorem coordinate_rank (T : Finset ι) :
    Module.finrank F (coordinate T) = T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have h : coordinate (∅ : Finset ι) = ⊥ := by
      apply le_bot_iff.mp
      intro a ha
      change a = 0
      exact funext fun i ↦ ha i (by simp)
    rw [h]
    simp
  | insert i T hi ih =>
    rw [← adjoin_axis, rank (axis_out hi), ih, Finset.card_insert_of_notMem hi]

end Words

end Shannon.Flags
