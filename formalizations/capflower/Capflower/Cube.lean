module

public import Capflower.Blocks

@[expose] public section

/-!
# The nine words

The first six words form three independent pairs labelled by CF. The last
three form a capset alphabet. Every weak triple meeting both sides has two
entries from the first, so the outer comparison is the ordered binary one.
-/

noncomputable section
namespace Shannon.Capflower
open Tensor Target Signed

private abbrev Word := Fin 3 × Fin 3 × Fin 3

private def first : Fin 3 → Fin 2 → Word :=
  ![![(0,0,2), (1,2,2)], ![(0,1,0), (2,2,0)], ![(1,1,1), (2,0,1)]]

private def last : Fin 3 → Word := ![(1,0,2), (2,1,1), (0,2,0)]

private def nine : Weighted.Reading (pair true (blocks 2) cap).val
    (product cf (product cf cf)).val where
  word := Sum.elim (Function.uncurry first) last
  projects := by
    change ∀ i j k : (Fin 3 × Fin 2) ⊕ Fin 3, _
    simp only [Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, Function.uncurry,
      Signed.product, Signed.pair, blocks, cf, cap, ternary, Model.graph, Weighted.prod, Weighted.pair, Block,
      C3, CF]
    split_ands <;> decide +kernel
  weights := by
    rintro (⟨i,j⟩ | i)
    · change (1 : NNReal) * (1 * 1) = 1
      simp
    · change (1 : NNReal) * (1 * 1) = cap.val.mass i
      simp [cap_mass]

variable {T : Graph} (V : Global T)

/-- A partition of a code alphabet into two ordered blocks. -/
lemma ordered_blocks {X Y H : Graph} {a b : ℝ}
    (R : Weighted.Reading (pair true X Y).val H.val)
    (ha : 0 < a) (hb : 0 < b) (hx : a ≤ V.val X) (hy : b ≤ V.val Y) :
    S V a b ≤ V.val H := by
  let G := sun a.toNNReal b.toNNReal (Real.toNNReal_pos.mpr ha)
  rw [ordered_value V _ _ hb, ← Binary.value V (g := G) hb rfl]
  exact (V.sun_pair (by rwa [Real.coe_toNNReal _ ha.le])
    (by rwa [Real.coe_toNNReal _ hb.le])).trans (V.transport _ _ R)

/-- The weighted form holds simultaneously with every other comparison. -/
theorem cube : S V (2 * V.val cf) (V.val cap) ≤ V.val cf ^ 3 := by
  refine (ordered_blocks V nine (mul_pos (by norm_num) (V.pos cf))
    (V.pos cap) (by simpa using blocks_le V 2) le_rfl).trans_eq ?_
  rw [V.multiply cf (product cf cf) _ rfl, V.multiply cf cf (product cf cf) rfl]
  ring

lemma cube_at {g : ℝ} (h : g ≤ V.val cap) :
    S V (2 * V.val cf) g ≤ V.val cf ^ 3 := by
  have hc := V.pos cf
  have hk := V.pos cap
  apply le_trans _ (cube V)
  refine ordered.mono V ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  intro i; fin_cases i
  · exact le_rfl
  exact h

end Shannon.Capflower
