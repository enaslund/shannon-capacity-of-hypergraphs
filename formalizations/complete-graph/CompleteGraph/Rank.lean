module

public import CompleteGraph.ColorTest

@[expose] public section

/-!
# Rank increments of the ordinary columns

Read the letters in order of increasing weight. A letter increases
the rank exactly when a linear combination of the coordinate functions
can be made one at the letter and zero everywhere earlier. Choosing
one such function at each increase gives a triangular family.
-/

noncomputable section
namespace Shannon.Complete.Trial.Rank
open Module Submodule Finset
open scoped Classical

variable {n : ℕ} (b : Bool) (u : Fin n → Color)

def highSpace := span E (Set.range (coord b u))

lemma direction (v : Vec) :
    (fun i => v.dot (column b (u i))) ∈ highSpace b u := by
  let U := highSpace b u
  have hc (j : Fin (width b)) : coord b u j ∈ U := subset_span ⟨j,rfl⟩
  have hw : 2 ≤ width b := by cases b <;> decide
  have hx := U.smul_mem v.x (hc ⟨0,by omega⟩)
  have hy := U.smul_mem v.y (hc ⟨1,hw⟩)
  have hz : (fun x => v.z*(column b (u x)).z) ∈ U := by
    by_cases h : 2 < width b
    · exact U.smul_mem v.z (hc ⟨2,h⟩)
    · have he (c : Color) : (column b c).z = 0 := by
        have hl : b = false := by cases b <;> simp_all [width]
        rw [hl]
        revert c
        decide
      simp_rw [he,mul_zero]
      exact U.zero_mem
  exact U.add_mem (U.add_mem hx hy) hz

lemma supported {f : Fin n → E} (hf : f ∈ highSpace b u) (i : Fin n) (h : u i = 0) :
    f i = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨j,rfl⟩ := hm
    exact off _ _ _ _ (by simp [active,h])
  | zero => rfl
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hx => simp [hx]

def Hit (i : Fin n) := ∃ f ∈ highSpace b u, f i = 1 ∧ ∀ j, j < i → f j = 0

def flag (i : Fin n) : ℝ := if Hit b u i then 1 else 0

lemma flag_nonneg (i : Fin n) : 0 ≤ flag b u i := by unfold flag; split <;> norm_num

lemma hit_active {i : Fin n} (hi : Hit b u i) : u i ≠ 0 := by
  obtain ⟨f,hf,h,_⟩ := hi
  exact fun a => one_ne_zero (h.symm.trans (supported b u hf i a))

lemma hit_of_nonzero {i : Fin n} {f : Fin n → E} (hf : f ∈ highSpace b u)
    (hn : f i ≠ 0) (hz : ∀ j, j < i → f j = 0) : Hit b u i := by
  refine ⟨(f i)⁻¹ • f,(highSpace b u).smul_mem _ hf,?_,?_⟩
  · simp [hn]
  · intro j hj; simp [hz j hj]

def pivot (i : Fin n) := if h : Hit b u i then h.choose else (0 : Fin n → E)

lemma pivot_spec {i : Fin n} (hi : Hit b u i) :
    pivot b u i ∈ highSpace b u ∧ pivot b u i i = 1 ∧ ∀ j, j < i → pivot b u i j = 0 := by
  rw [pivot,dite_eq_left hi]
  exact hi.choose_spec

lemma triangular :
    LinearIndependent E (fun i : {i // Hit b u i} =>
      (⟨pivot b u i, (pivot_spec b u i.property).1⟩ : highSpace b u)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g eq i
  have h := congrArg (highSpace b u).subtype eq
  simp only [map_sum,map_smul,map_zero,Submodule.subtype_apply] at h
  induction i using (wellFounded_lt (α := {i : Fin n // Hit b u i})).induction with
  | h i ih =>
    have q := congrFun h i.val
    rw [Finset.sum_apply,sum_eq_single i] at q
    · simpa [(pivot_spec b u i.property).2.1] using q
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with e|e
      · simp [ih j e]
      · simp [(pivot_spec b u j.property).2.2 i.val e]
    · simp

theorem count : ∑ i, flag b u i ≤ (width b:ℝ) := by
  have hf : finrank E (highSpace b u) ≤ width b :=
    (finrank_range_le_card _).trans_eq (Fintype.card_fin _)
  have h := (triangular b u).fintype_card_le_finrank.trans hf
  rw [Fintype.card_subtype,card_filter] at h
  unfold flag
  exact_mod_cast h

end Shannon.Complete.Trial.Rank
