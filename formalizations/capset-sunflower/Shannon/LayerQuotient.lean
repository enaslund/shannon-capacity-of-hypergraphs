module

public import Shannon.Target

@[expose] public section

/-!
# Quotients on arbitrary finite subsets

Empty blocks can arise under a random projection. Give each block its
own auxiliary isolated vertex of weight ε and let ε tend to zero. This
makes the nonzero-graph quotient theorem applicable to every outcome.
-/

noncomputable section

namespace Shannon.Layer

open Tensor Target
variable {T : Graph}
open scoped Classical

variable {ι β : Type} [Fintype β]
  (V : Global T) (G : Model ι) (w : ι → ℝ)

def block (s : Finset ι) : Model ↥s :=
  ⟨fun i j k => G.H i.val j.val k.val, fun i => G.diag i.val⟩

def cost (s : Finset ι) := (block G s).price V (fun i => w i.val)

lemma cost_nonneg (s : Finset ι) : 0 ≤ cost V G w s := (block G s).nonneg _ _

lemma cost_mono {s t : Finset ι} (h : s ⊆ t) : cost V G w s ≤ cost V G w t := by
  by_cases hs : ∃ i : s, 0 < w i.val
  · obtain ⟨i, hi⟩ := hs
    unfold cost
    rw [(block G s).eq V ⟨i, hi⟩, (block G t).eq V ⟨⟨i.val, h i.property⟩, hi⟩]
    exact V.transport _ _ ⟨fun i => ⟨i.val, h i.property⟩, fun _ _ _ p => p, fun _ => rfl⟩
  · rw [cost, Model.price, dite_eq_right hs]
    exact cost_nonneg _ _ _ _

lemma cost_univ [Fintype ι] : cost V G w Finset.univ = G.price V w := by
  by_cases h : ∃ i, 0 < w i
  · obtain ⟨i, hi⟩ := h
    rw [cost, (block G Finset.univ).eq V ⟨⟨i, Finset.mem_univ _⟩, hi⟩, G.eq V ⟨i, hi⟩]
    exact le_antisymm
      (V.transport _ _ ⟨fun a => a.val, fun _ _ _ p => p, fun _ => rfl⟩)
      (V.transport _ _ ⟨fun a => ⟨a, Finset.mem_univ _⟩, fun _ _ _ p => p, fun _ => rfl⟩)
  · have he : ¬ ∃ i : (Finset.univ : Finset ι), 0 < w i.val :=
      fun ⟨i, hi⟩ => h ⟨i.val, hi⟩
    rw [cost, Model.price, dite_eq_right he, Model.price, dite_eq_right h]

def independent (β : Type) : Model β := ⟨fun i j k => i = j ∧ j = k, fun _ => ⟨rfl, rfl⟩⟩

lemma independent_price (v : β → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (independent β).price V v = ∑ i, v i := by
  refine ((independent β).upper V hv).antisymm ?_
  by_cases h : ∃ i, 0 < v i
  · let X := (independent β).graph v h
    rw [(independent β).eq V h]
    have hc := V.code_bound X (by decide : 0 < 1) (fun (i : β) (_ : Fin 1) => i)
      (fun _ _ _ hh => hh 0)
    simpa [X, Model.graph, Real.coe_toNNReal _ (hv _)] using hc
  · push Not at h
    exact (Finset.sum_nonpos fun i _ => h i).trans ((independent _).nonneg V _)

private def extra (s : Finset ι) (δ : ℝ) (hδ : 0 < δ) : Graph :=
  ⟨Weighted.pair false ⟨↥s, (block G s).H, (block G s).diag, fun i => (w i.val).toNNReal⟩
    (Binary.atom δ hδ).val, Sum.inr (), Real.toNNReal_pos.mpr hδ⟩

private lemma extra_price (s : Finset ι) (δ : ℝ) (hδ : 0 < δ) :
    cost V G w s ≤ V.val (extra G w s δ hδ) := by
  by_cases hs : ∃ i : s, 0 < w i.val
  · rw [cost, (block G s).eq V hs]
    exact V.transport _ _ ⟨Sum.inl, fun _ _ _ p => p, fun _ => rfl⟩
  · rw [cost, Model.price, dite_eq_right hs]
    exact (V.pos _).le

private lemma quotient_positive (M : Model β) (s : Finset ι) (t : β → Finset ι) (v : β → ℝ)
    (hs : ∃ i : s, 0 < w i.val) (hv : ∃ b, 0 < v b)
    (sub : ∀ b, t b ⊆ s) (proj : ∀ a b c i j k,
      i ∈ t a → j ∈ t b → k ∈ t c → G.H i j k → M.H a b c)
    (le : ∀ b, v b ≤ cost V G w (t b)) :
    M.price V v ≤ cost V G w s := by
  have : Nonempty β := ⟨hv.choose⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hc : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  let δ := ε / Fintype.card β
  have hδ : 0 < δ := div_pos hε hc
  let X := (block G s).graph (fun i => w i.val) hs
  let Y := (independent β).graph (fun _ => δ) ⟨hv.choose, hδ⟩
  let B (b : β) := extra G w (t b) δ hδ
  let P := Binary.union X Y
  let D : Projection P.val (M.graph v hv).val (fun b => (B b).val) :=
    { map := fun b x => match x with
        | .inl i => .inl ⟨i.val, sub b i.property⟩
        | .inr _ => .inr b
      projects := by
        intro a b c x y z h
        cases x <;> cases y <;> cases z <;>
          simp [P, Binary.union, X, Y, Weighted.pair, Model.graph, block, independent] at h ⊢
        · exact proj _ _ _ _ _ _ (Subtype.property _) (Subtype.property _) (Subtype.property _) h
        · obtain ⟨rfl, rfl⟩ := h
          exact M.diag _
      within := by
        intro a x y z h
        cases x <;> cases y <;> cases z <;>
          simp [P, Binary.union, X, Y, B, extra, Binary.atom, Weighted.atom, Weighted.pair,
            Model.graph, block, independent] at h ⊢
        exact h
      weights := by intro a x; cases x <;> rfl }
  have hy : V.val Y = ε := by
    rw [show V.val Y = (independent β).price V (fun _ => δ) from
      ((independent β).eq V ⟨hv.choose, hδ⟩).symm, independent_price V _ (fun _ => hδ.le)]
    simp [δ, mul_div_cancel₀ _ hc.ne']
  rw [M.eq V hv, cost, (block G s).eq V hs, ← hy, ← Binary.union_price]
  refine V.quotient P _ B D ?_
  intro b
  change ((v b).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal']
  exact max_le ((le b).trans (extra_price V G w _ _ _)) (V.pos _).le

theorem quotient (M : Model β) (s : Finset ι) (t : β → Finset ι) (v : β → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (sub : ∀ b, t b ⊆ s) (proj : ∀ a b c i j k,
      i ∈ t a → j ∈ t b → k ∈ t c → G.H i j k → M.H a b c)
    (le : ∀ b, v b ≤ cost V G w (t b)) :
    M.price V v ≤ cost V G w s := by
  by_cases hv : ∃ b, 0 < v b
  · apply quotient_positive V G w M s t v _ hv sub proj le
    obtain ⟨b, hb⟩ := hv
    by_contra hs
    have h : cost V G w s ≤ 0 := by
      refine ((block G s).upper V (w := fun i => w i.val) (fun i => hw _)).trans ?_
      exact Finset.sum_nonpos fun i _ => not_lt.mp (fun he => hs ⟨i, he⟩)
    exact hb.not_ge ((le b).trans ((cost_mono V G w (sub b)).trans h))
  · rw [Model.price, dite_eq_right hv]
    exact cost_nonneg _ _ _ _

end Shannon.Layer
