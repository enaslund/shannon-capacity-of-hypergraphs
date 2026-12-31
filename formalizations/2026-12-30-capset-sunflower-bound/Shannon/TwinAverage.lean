module

public import Shannon.TwinDelay
public import Shannon.TwinEnd

@[expose] public section

/-!
# Expected cost of the second row
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {D z : ℝ} {P Q : Test E}

def second (V : Global cap) (D : ℝ) (j : ℕ) :=
  (1-dyad (j+2))*reserve D (j+1) + dyad (j+4) *
    (reserve (normalRate V) (j+2) + reserve D (j+2))

lemma second_mean (hj : 4 ≤ j) (H : Plan k j V P Q D z) (h : Above (j+2) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (a : Form E) (hn : 2 < n) :
    second V D j * (∑ i ∈ keep L s (front a), w i) ≤
      𝔼 B : Draw E (n+1), (cost V G w (test (late P) L s a 1 (read B) ∪
        keep L m (insert Q (prepend a (read B)))) - z * (∑ i ∈ keep L m (one a (read B 0)), w i)) := by
  let Z := keep L s (front a)
  let Y (b : Form E) := ∑ i ∈ hold L s a b, w i
  let R (b : Form E) := ∑ i ∈ survivors L s a b, w i
  let t := reserve (normalRate V) (j+2)
  let u := reserve D (j+2)
  let La (i : β) := cut a (L i)
  let pay (B : Rows E) := cost V G w (test (late P) L s a 1 B ∪ keep L m (insert Q (prepend a B))) -
    z * (∑ i ∈ keep L m (one a (B 0)), w i)
  have f := after_one h a
  have hp := p.front h.flags a (subset L s (front a)) (fun _ hi => (kept.mp hi).2)
  have m₁ : (𝔼 b, R b) = (1-dyad (j+2)) * ∑ i ∈ Z, w i :=
    mass_mean w La Z front (fun _ hi => prob_hit (f.flags.dims hi).2.1)
  have m₂ : (𝔼 b, Y b) = dyad (j+4) * ∑ i ∈ Z, w i :=
    mass_mean w L Z missed (fun _ hi => prob_miss (h.flags.dims (kept.mp hi).1).2.2)
  have m₃ : (𝔼 b, Y (a+b)) = 𝔼 b, Y b :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  rw [first_row n pay]
  refine le_trans (b := reserve D (j+1) * (𝔼 b, R b) +
    (t * (𝔼 b, Y b) + u * (𝔼 b, Y (a+b)))) ?_ ?_
  · rw [m₃,m₂,m₁]
    unfold second t u Z; exact le_of_eq (by ring)
  simp_rw [Finset.mul_expect,← Finset.expect_add_distrib]
  apply mean_le
  intro b
  rw [← Fintype.expect_const (ι := Draw E n) (t*Y b + u*Y (a+b))]
  refine (add_le_add (H.last (after_two h a b)
    (hp.front f.flags b (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw hn) le_rfl).trans ?_
  rw [← Finset.expect_add_distrib]
  apply mean_le
  intro A
  let T := test (late P) La Z b 0 (read A)
  let U := keep (fun i => cut b (La i)) (keep L m (one a b)) (late Q (read A))
  have eq : keep L m (insert Q (prepend a (prepend b (read A)))) = U := by
    ext i
    simp only [U,kept,and_assoc]
    rfl
  have sp := refund V (by omega) h (p k rfl).1 p hw (t := T) (u := U) (a := a) (b := b)
    (test_front _ _ _ _ _ _) (subset _ _ _) (H.value _ (by omega))
  have incl : keep La Z (missed b) ∪ (T ∪ U) ⊆ test (late P) L s a 1 (prepend b (read A)) ∪ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with mi|hi
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp mi).1,.inl (kept.mp mi).2⟩)
    · exact (Finset.union_subset_union (fun _ => advance) (Finset.Subset.refl _)) hi
  unfold pay
  rw [eq]
  rw [sub_add_eq_add_sub]
  exact sub_le_sub (sp.trans (cost_mono V G w incl)) le_rfl

end Shannon.Layer.Active.Chain.Twin
