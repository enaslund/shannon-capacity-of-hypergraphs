module

public import Shannon.AxialStep

@[expose] public section

/-!
# Quotients inside a region

A quotient may be an internal node of a larger comparison. Keep the
disjoint union of its witnesses with their actual physical readings,
including every choice of labels for sites with more than one role.
-/

noncomputable section
namespace Shannon.Region
open Tensor Axial
open scoped NNReal

variable {G T : Graph} {V : Global T} {ι : Type} [Fintype ι] [Nonempty ι]

theorem node (M : Model ι) {P : ι → G.val.Letter → Prop} {w : ι → ℝ}
    {p : G.val.Letter → Prop} (A : ∀ i, Has V (host G) (P i) (w i))
    (mem : ∀ i x, P i x → p x)
    (test : ∀ i j k x y z, P i x → P j y → P k z → G.val.H x y z → M.H i j k) :
    Has V (host G) p (M.price V w) :=
  combine (host G) G.val.diag M A mem test

/-- A list with all readings diagonal contributes the sum of its weights. -/
lemma independent {α : Type} {G : Graph} {f : α → G.val.Letter}
    {l : List α} {p : G.val.Letter → Prop} (V : Global T)
    (hn : l.Nodup) (hl : ∀ x ∈ l, p (f x))
    (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, G.val.H (f x) (f y) (f z) → x = y ∧ y = z)
    (h : 0 < (l.map fun x => (G.val.mass (f x) : ℝ)).sum) :
    Has V (host G) p (l.map fun x => (G.val.mass (f x) : ℝ)).sum := by
  let t (i : Fin l.length) := f (l.get i)
  have e : (l.map fun x => (G.val.mass (f x) : ℝ)).sum = ∑ i, (G.val.mass (t i) : ℝ) := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (by
      simpa only [List.map_ofFn, t, Function.comp_def] using
        (congrArg (List.map fun x => (G.val.mass (f x) : ℝ)) (List.ofFn_get l)).symm)
  rw [e] at h ⊢
  obtain ⟨i, hi⟩ : ∃ i, 0 < (G.val.mass (t i) : ℝ) := by
    by_contra! he
    exact h.not_ge (Finset.sum_nonpos fun i _ => he i)
  let X : Graph :=
    ⟨⟨Fin l.length, fun i j k => G.val.H (t i) (t j) (t k), fun _ => G.val.diag _,
        fun i => G.val.mass (t i)⟩, i, NNReal.coe_pos.mp hi⟩
  refine ⟨h, X, ?_, ⟨t, fun i => hl _ (l.get_mem i), fun _ _ _ e => e, fun _ => rfl⟩⟩
  have hc : IsCode X.val.H (fun i : Fin l.length => fun _ : Fin 1 => i) := by
    intro i j k hh
    obtain ⟨e₁, e₂⟩ := hd _ (l.get_mem i) _ (l.get_mem j) _ (l.get_mem k) (hh 0)
    exact ⟨List.nodup_iff_injective_get.mp hn e₁, List.nodup_iff_injective_get.mp hn e₂⟩
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    using V.code_bound X (by decide : 0 < 1) _ hc

end Shannon.Region
