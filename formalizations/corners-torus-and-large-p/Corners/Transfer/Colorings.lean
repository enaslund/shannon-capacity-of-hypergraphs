module

public import Corners.Transfer.Closed

/-! # Transferring three colorings with arbitrarily small loss -/

public section
noncomputable section
namespace Corners.Transfer
open MeasureTheory Set Filter Topology

/-- Colors are used only at points whose phases belong to their
prescribed sets. Every pair in S uses three such points. -/
theorem colorings {A : Type} [Fintype A] {d : ℕ} {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {π : ∀ n, ZMod (m n) →+ Torus d} (hw : UniformLimit π)
    (C : ∀ n, Fin 3 → ZMod (m n) → A) (ok : A → A → A → Prop)
    (D : Fin 3 → A → Set (Torus d)) (hc : ∀ i a, IsClosed (D i a))
    (hD : ∀ n i z, π n z ∈ D i (C n i z))
    {b : ℝ} (hb : ∀ n, b ≤ allowedFraction (C n) ok) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (ξ ζ : Torus d) (F : Fin 3 → Torus d → A) (S : Block d),
      0 < q ∧ (∀ i a, MeasurableSet {x | F i x = a}) ∧
      MeasurableSet S ∧ b-ε ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → ok (F 0 x) (F 1 y) (F 2 (x+y)) ∧
        ξ + q • x ∈ D 0 (F 0 x) ∧ ζ + q • y ∈ D 1 (F 1 y) ∧
        ξ + ζ + q • (x+y) ∈ D 2 (F 2 (x+y)) := by
  have : Nonempty A := ⟨C 0 0 0⟩
  obtain ⟨ρ,B,hρ,hB,hv,hd⟩ := closed_control (D := fun u : Fin 3 × A => D u.1 u.2)
    (fun u => hc _ _) (by positivity : 0 < ε/6)
  let P (n) : Test A (ZMod (m n)) := ⟨C n 0,C n 1,C n 2,ok⟩
  have h (n) : b ≤ score (P n) 0 := by
    rw [score,double_mean]
    apply (hb n).trans_eq
    unfold allowedFraction
    congr 3
    ext z
    classical
    simp [Test.ok,P]
  obtain ⟨n,q,J,u,v,S,hq,hm,he,hS,hs,ht⟩ := approximate hw hρ (half_pos hε) P h
  obtain ⟨T,hts,hmT,hT,hgood⟩ := remove_bad hB hq (π n u) (π n v) hS
  let r : Fin 3 → ZMod (m n) := ![u,v,u+v]
  let F (i) (x) := C n i (r i + J x)
  have valid (i) (x) (h : π n (r i) + q • x ∉ B) :
      π n (r i) + q • x ∈ D i (F i x) := by
    refine hd (i,F i x) _ _ h (hD n i (r i + J x)) ?_
    rw [map_add,dist_add_left,dist_comm,dist_eq_norm]
    exact he x
  refine ⟨q,π n u,π n v,F,T,hq,?_,hmT,by linarith,?_⟩
  · intro i a
    exact (Set.to_countable {j : ℤ | C n i (r i+j) = a}).measurableSet.preimage hm
  · intro x y hz
    obtain ⟨hx,hy,hxy⟩ := hgood x y hz
    refine ⟨ht _ _ (hts hz),valid 0 x hx,valid 1 y hy,?_⟩
    rw [← map_add] at hxy ⊢
    exact valid 2 _ hxy

end Corners.Transfer
