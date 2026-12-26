module

public import Shannon.Inputs

@[expose] public section

/-!
# Closing a physical product
A zero mask on a finite set of positions gives a letter of a tensor power.
This description also works for nonconsecutive subsets of positions.
-/
noncomputable section
namespace Shannon.Schedule
open Tensor Region
open scoped NNReal

variable {T : Graph} (V : Global T) (v : ℕ → ℝ)

def bit (j : ℕ) (x : Finset ℕ) : Fin 2 := if j ∈ x then 0 else 1

lemma cube (hv : ∀ j, 0 < v j) (J : Finset ℕ) :
    ∃ G : Graph, V.val G = ∏ j ∈ J, Binary.s V (v j) ∧
    ∃ f : Finset ℕ → G.val.Letter,
      (∀ x y z : Finset ℕ, x ⊆ J → y ⊆ J → z ⊆ J → G.val.H (f x) (f y) (f z) →
        ∀ j, S2 (bit j x) (bit j y) (bit j z)) ∧
      ∀ x : Finset ℕ, x ⊆ J → (G.val.mass (f x) : ℝ) = ∏ j ∈ x, v j := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Binary.atom 1 one_pos, by simp [Binary.atom_price], fun _ => (), ?_, ?_⟩
    · intro x y z hx hy hz
      simp only [Finset.subset_empty] at hx hy hz
      simp [hx,hy,hz,bit,S2]
    · simp [Binary.atom,Weighted.atom]
  | @insert k J hk ih =>
    obtain ⟨G,hG,f,rel,mass⟩ := ih
    let B := Binary.sun (v k)
    have sub (x : Finset ℕ) (hx : x ⊆ insert k J) : x.erase k ⊆ J :=
      fun i hi => (Finset.mem_insert.mp (hx (Finset.mem_erase.mp hi).2)).resolve_left (Finset.mem_erase.mp hi).1
    refine ⟨Signed.product B G, ?_, fun x => (bit k x,f (x.erase k)), ?_, ?_⟩
    · rw [V.multiply B G _ rfl, hG, Finset.prod_insert hk]
      rfl
    · intro x y z hx hy hz h j
      by_cases he : j = k
      · subst j
        exact h.1
      simpa [bit,he] using rel _ _ _ (sub x hx) (sub y hy) (sub z hz) h.2 j
    · intro x hx
      change ((B.val.mass (bit k x) * G.val.mass (f (x.erase k)) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul,mass _ (sub _ hx)]
      by_cases h : k ∈ x
      · rw [← Finset.mul_prod_erase x v h]
        simp [B,Binary.sun,Weighted.sun,bit,h,Real.coe_toNNReal _ (hv _).le]
      · simp [B,Binary.sun,Weighted.sun,bit,h]

namespace Base
variable {α : Type} [Fintype α] [Nonempty α] {V v} {B : Base α}
variable {a b c : ℝ} {J : Finset ℕ}

lemma close (hv : ∀ j, 0 < v j) (hw : ∀ i, 0 < B.w i)
    (π : Raw α → Fin 3)
    (proj : ∀ x y z, (B.host v).H x y z → Ak 2 (π x) (π y) (π z))
    (A : Has V (B.host v) (fun x => inSet J x ∧ π x = 0) a)
    (K : Has V (B.host v) (fun x => inSet J x ∧ π x = 1) b)
    (L : Has V (B.host v) (fun x => inSet J x ∧ π x = 2) c) :
    signedCost V a b c ≤ (∏ j ∈ J, Binary.s V (v j)) * B.M.price V B.w := by
  obtain ⟨G,hG,f,hr,hm⟩ := cube V v hv J
  have hex : ∃ i, 0 < B.w i := ⟨Classical.arbitrary α,hw _⟩
  let X := B.M.graph B.w hex
  let g : Raw α → (Signed.product G X).val.Letter := fun x => (f x.2,x.1)
  have rel (x y z : Raw α) (hx : inSet J x) (hy : inSet J y) (hz : inSet J z)
      (he : (Signed.product G X).val.H (g x) (g y) (g z)) : (B.host v).H x y z :=
    ⟨he.2,hr _ _ _ hx hy hz he.1⟩
  rw [signedCost, ← hG, B.M.eq V hex, ← V.multiply G X (Signed.product G X) rfl]
  apply Region.quotient (D := B.host v) (P := fun i x => inSet J x ∧ π x = i)
    Target.signed _ _ g
  · rintro _ _ _ x y z ⟨hx,rfl⟩ ⟨hy,rfl⟩ ⟨hz,rfl⟩ he
    exact proj _ _ _ (rel _ _ _ hx hy hz he)
  · exact fun _ _ _ _ hx hy hz => rel _ _ _ hx.1 hy.1 hz.1
  · intro i x hx
    change ((G.val.mass (f x.2) * (B.w x.1).toNNReal : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul,hm _ hx.1,Real.coe_toNNReal _ (hw _).le]
    rfl
  · intro i
    fin_cases i
    · exact A
    · exact K
    · exact L

lemma close_arm (hv : ∀ j, 0 < v j) (hw : ∀ i, 0 < B.w i) {e : Option ℕ}
    (A : B.Arm v V J e 0 a) (K : B.Arm v V J e 1 b) (L : B.Arm v V J e 2 c) :
    signedCost V a b c ≤ (∏ j ∈ J, Binary.s V (v j)) * B.M.price V B.w :=
  close hv hw (fun x => Orders.label e (B.cell x))
    (fun _ _ _ h => Orders.signed_projection e (physical_of h)) A K L

end Base
end Shannon.Schedule
