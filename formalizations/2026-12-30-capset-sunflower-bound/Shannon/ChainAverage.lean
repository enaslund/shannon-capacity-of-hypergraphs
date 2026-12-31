module

public import Shannon.ChainSplit

@[expose] public section

/-!
# Averaging one cut

Debit the marks at the common rate as soon as they are selected.
This keeps the expected flag contribution separate even though the
events at neighboring ranks can be correlated.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


variable {c u₀ : ℝ}

def net (V : Global cap) (G : Model β) (w : β → ℝ) (s m : Finset β) :=
  cost V G w (s ∪ m) - rate V * ∑ i ∈ m, w i

def test (L : β → Flag E) (s : Finset β) (a : Form E) (r : ℕ) (A : Rows E) :=
  keep (fun i => cut a (L i)) (keep L s (front a)) (play r A)

omit [Finite E] in
lemma test_front (L : β → Flag E) (s : Finset β) (a : Form E) (r : ℕ) (A : Rows E) :
    test L s a r A ⊆ keep L s (front a) := subset _ _ _

omit [Finite E] in
lemma advance {A : Rows E} {a : Form E} {i : β}
    (hi : i ∈ test L s a r A) : i ∈ keep L s (play (r+1) (prepend a A)) := by
  obtain ⟨hi,p⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1,.inr ⟨(kept.mp hi).2,p⟩⟩

def evolve (d : ℕ) (c u₀ : ℝ) :=
  (1-dyad d)*c + dyad (d+1)*u₀

lemma cut_mean {k : ℕ} (hg : Symm G) (h : Linked d G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i)
    (Q : Rows E → Finset β)
    (sub : ∀ A, Q A ⊆ m)
    (permitted : ∀ A, u₀ = (slope V / 2) / den d ∨
      (Flat E k V d u₀ ∧ ∀ ⦃i⦄, i ∈ Q A → hit (A 0) (L i).1))
    (ih : ∀ a, c * (∑ i ∈ keep L s (front a), w i) ≤
      𝔼 B : Draw E n, net V G w (test L s a r (read B)) (Q (prepend a (read B)))) :
    evolve d c u₀ * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E (n+1), net V G w (keep L s (play (r+1) (read A))) (Q (read A)) := by
  have h₁ := mass_mean w L s front (p := 1-dyad d) (fun _ hi => prob_hit (h.flags.dims hi).2.1)
  have h₂ := mass_mean w L s missed (p := dyad (d+1)) (fun _ hi => prob_miss (h.flags.dims hi).2.2)
  let f (A : Rows E) := net V G w (keep L s (play (r+1) A)) (Q A)
  rw [first_row n f]
  refine le_trans (b := c*(𝔼 a, ∑ i ∈ keep L s (front a), w i) +
      u₀*(𝔼 a, ∑ i ∈ keep L s (missed a), w i))
    (by rw [h₁,h₂]; unfold evolve; exact le_of_eq (by ring)) ?_
  rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
  apply mean_le
  intro a
  rw [← Fintype.expect_const (ι := Draw E n) (u₀ * (∑ i ∈ keep L s (missed a), w i))]
  refine (add_le_add (ih a) le_rfl).trans ?_
  rw [← Finset.expect_add_distrib]
  apply mean_le
  intro B
  let A := read B
  have sp := h.split V p hg hw (test_front L s a r A) (sub (prepend a A)) (permitted (prepend a A))
  have incl : keep L s (missed a) ∪ (test L s a r A ∪ Q (prepend a A)) ⊆
      keep L s (play (r+1) (prepend a A)) ∪ Q (prepend a A) := by
    intro i hi
    rcases Finset.mem_union.mp hi with mi|hi
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp mi).1,.inl (kept.mp mi).2⟩)
    · exact (Finset.union_subset_union (fun _ => advance) (Finset.Subset.refl _)) hi
  unfold f net
  rw [sub_add_eq_add_sub]
  exact sub_le_sub (sp.trans (cost_mono V G w incl)) le_rfl

end Shannon.Layer.Active.Chain
