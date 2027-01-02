module

public import Corners.Coding.Trial
public import Corners.Coding.Conditional

/-!
# Splitting a mass into two conditional probabilities

The first factor uses the mass of a joint residue class. The second
can redistribute that mass among the lifts in this class.
-/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset
open scoped Classical

variable {p m : ℕ} {I C : Type}

theorem split (T : I → ℤ) (c : I → C)
    (hc : ∀ i j, c i = c j → (T i : ZMod p) = T j ∧ (T i : ZMod m) = T j)
    (f : ℤ → ℝ) (hf : ∀ z, 0 < f z) (hs : Summable f) {H : ℝ} (hH : 0 < H)
    (h : ∀ x : ZMod p, ∀ S : Finset ℤ, (∀ z ∈ S, (z : ZMod p) = x) → ∑ z ∈ S, f z ≤ H)
    (B : I → ℤ → ℝ) (hB : ∀ i z, 0 ≤ B i z) (he : ∀ i j, c i = c j → B i = B j)
    (hb : ∀ i, ∀ S : Finset ℤ, (∀ z ∈ S, (z : ZMod p) = T i ∧ (z : ZMod m) = T i) →
      ∑ z ∈ S, B i z ≤ atomMass f (fun z => ((z : ZMod p),(z : ZMod m))) (T i,T i)) :
    ∃ w v : I → ℝ, Cost (fun i => (T i : ZMod p)) (fun i => (T i : ZMod m)) w ∧
      Cost c T v ∧ ∀ i, w i * v i = B i (T i) / H := by
  let X (z : ℤ) := (z : ZMod p)
  let Y (z : ℤ) := (z : ZMod m)
  let F (z : ℤ) := (X z,Y z)
  let M i := atomMass f F (F (T i))
  have hn : ∀ z, 0 ≤ f z := fun z => (hf z).le
  have ne (i) : 0 < M i := (hf _).trans_le (atom_ge hn hs F _)
  refine ⟨fun i => M i/H,fun i => B i (T i)/M i,
    ⟨fun i => div_nonneg (ne i).le hH.le,?_⟩,⟨fun i => div_nonneg (hB _ _) (ne i).le,?_⟩,?_⟩
  · intro i
    refine ⟨fun y => atomMass f F (X (T i),y) / H,
      ⟨fun _ => div_nonneg (atom_nn hn _ _) hH.le,?_⟩,fun j hj => ?_⟩
    · intro s
      rw [← sum_div,div_le_one hH]
      apply (atom_split hn hs X Y (X (T i)) s).trans
      apply hasSum_le_of_sum_le (atom_sum hs X (X (T i)))
      intro u
      apply le_trans _ (h (X (T i)) (u.filter (fun z => X z = X (T i)))
        (fun _ hz => (mem_filter.mp hz).2))
      rw [sum_filter]
      exact sum_le_sum fun z _ => by split_ifs <;> exact le_rfl
    · change X (T j) = X (T i) at hj
      dsimp only [M,F,Y]
      rw [hj]
  · intro i
    let A := {z | F z = F (T i)}
    refine ⟨A.indicator (fun z => B i z / M i),⟨fun z => Set.indicator_nonneg
      (fun _ _ => div_nonneg (hB i _) (ne i).le) _,?_⟩,fun j hj => ?_⟩
    · intro s
      rw [sum_indicator_eq_sum_filter s (fun _ => fun z => B i z / M i) (fun _ => A) (fun z => z),
        ← sum_div,div_le_one (ne i)]
      apply hb
      intro z hz
      have hz' : F z = F (T i) := (mem_filter.mp hz).2
      exact ⟨congrArg Prod.fst hz',congrArg Prod.snd hz'⟩
    · have hz : F (T j) = F (T i) := Prod.ext (hc j i hj).1 (hc j i hj).2
      have hM : M j = M i := by unfold M; rw [hz]
      dsimp only
      rw [Set.indicator_of_mem (show T j ∈ A from hz),hM,he j i hj]
  · intro i
    have := ne i
    field_simp

end Corners.Coding
