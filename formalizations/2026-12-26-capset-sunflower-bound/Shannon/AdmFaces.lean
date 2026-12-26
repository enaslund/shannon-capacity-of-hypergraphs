module

public import Shannon.AdmSupport

@[expose] public section

/-! # Evaluating a signed support on the boundary -/
namespace Shannon.Adm

open Tensor Target AdmCircuit

variable (V : Global adm)

set_option maxHeartbeats 600000 in
lemma signed_binary {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    A V x y z ≤ S V y x + z := by
  let B := ordered.graph ![y,x] ⟨0,hy⟩
  let D := Binary.atom z hz
  let f : Fin 3 → Fin 2 ⊕ Unit := ![.inl 1,.inl 0,.inr ()]
  rw [A,S,Target.signed.eq V ⟨0,hx⟩,ordered.eq V ⟨0,hy⟩]
  have he : V.val D = z := Binary.atom_price V z hz
  conv_rhs => rw [← he,← V.additive B D (Binary.union B D) rfl]
  refine V.transport _ _ ⟨f,?_,?_⟩
  · change ∀ i j k : Fin 3, _
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [B,D,f,Binary.atom,Binary.union,Weighted.pair,Weighted.atom,
        Model.graph,ordered,Target.signed,S2,Ak]
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
lemma signed_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : A V x y y ≤ x + y := by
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

variable {V} {p : Tr ℝ}

lemma Lower.sun (h : Lower V p) (hc : 0 ≤ p.c) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    p.b*x + p.a*y ≤ S V x y := by
  apply le_of_forall_pos_le_add
  intro ε he
  linarith only [mul_nonneg hc he.le,h y x ε hy hx he,signed_binary V hy hx he]

lemma Lower.axis (h : Lower V p) (hb : 0 ≤ p.b) (hc : 0 ≤ p.c) : p.a ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  linarith only [mul_nonneg hb he.le,mul_nonneg hc he.le,h 1 ε ε zero_lt_one he he,
    signed_pair V zero_lt_one he]

lemma Lower.arms (h : Lower V p) (ha : 0 ≤ p.a) : p.b+p.c ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  linarith only [mul_nonneg ha he.le,h ε 1 1 he zero_lt_one zero_lt_one,
    signed_pair V he zero_lt_one]

lemma single : Lower V ⟨0,1,0⟩ := by
  intro x y z _ _ _
  simpa using (show y ≤ A V x y z from Target.signed.lower V ![x,y,z] 1)

end Shannon.Adm
