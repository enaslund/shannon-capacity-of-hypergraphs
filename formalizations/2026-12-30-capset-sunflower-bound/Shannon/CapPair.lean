module

public import Shannon.Target

@[expose] public section

/-! # The two positive signs form a complete pair -/
namespace Shannon.Layer
open Tensor Target
variable (V : Global cap)

set_option maxHeartbeats 600000 in
lemma pair_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : A V x y y ≤ x + y := by
  let B := Binary.atom x hx
  let D := Binary.atom y hy
  let f : Fin 3 → Unit ⊕ Unit := ![.inl (),.inr (),.inr ()]
  rw [A,Target.signed.eq V ⟨0,hx⟩]
  have he : V.val (Binary.union B D) = x+y := by
    rw [V.additive B D _ rfl,Binary.atom_price,Binary.atom_price]
  rw [← he]
  refine V.transport _ _ ⟨f,?_,?_⟩
  · change ∀ i j k : Fin 3, _
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [B,D,f,Binary.atom,Binary.union,Weighted.pair,Weighted.atom,
        Model.graph,Target.signed,Ak]
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl

end Shannon.Layer
