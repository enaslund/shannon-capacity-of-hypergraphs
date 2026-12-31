module

public import Shannon.NormalGeometry
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Probability of each normal

Prepending a random row gives full rank if the remaining rows have
full rank on its kernel. For a prescribed normal, the first row must
also vanish on the lower space. A change of coordinates takes this
calculation to any nonzero label.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E]
  [AddCommGroup D] [Module F D] [Fintype D] {G : Model β}
  {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {d : ℕ} {A : D →ₗ[F] Form E} {p q u : D}

def prepend (a : Form E) (A : D →ₗ[F] Form E) : F × D →ₗ[F] Form E :=
  (LinearMap.id.smulRight a).coprod A

lemma average (f : (F × D →ₗ[F] Form E) → ℝ) :
    (𝔼 B, f B) = 𝔼 a, 𝔼 A, f (prepend a A) := by
  let e : Form E × (D →ₗ[F] Form E) ≃ (F × D →ₗ[F] Form E) :=
    (Equiv.prodCongr (LinearMap.ringLmapEquivSelf F F (Form E)).symm.toEquiv
      (Equiv.refl _)).trans (LinearMap.coprodEquiv F).toEquiv
  rw [← Fintype.expect_equiv e (fun p => f (prepend p.1 p.2)) _ (fun _ => rfl),
    ← Finset.univ_product_univ,Finset.expect_product]

omit [Fintype D] [Finite E] in
lemma full_prepend {a : Form E} {U : Space E} (ha : hit a U)
    (h : full A (U ⊓ a.ker)) : full (prepend a A) U := by
  rintro ⟨b,p⟩ hp
  by_cases e : p = 0
  · subst p
    have hb : b = 1 := ((show ∀ x : F, x=0 ∨ x=1 by decide) _).resolve_left
      (fun he => hp (Prod.ext he rfl))
    simpa [prepend,hb]
  obtain ⟨x,hx,k⟩ := hit_iff.mp (h p e)
  have z : a x = 0 := hx.2
  exact hit_iff.mpr ⟨x,hx.1,by simp [prepend,z,k]⟩

omit [Fintype D] [Finite E] in
lemma flat_front {a : Form E} (ha : front a X) (hX : X.1 ≤ X.2)
    (h : flat A (cut a X)) : flat (prepend a A) X := by
  rintro ⟨b,p⟩ hp
  obtain ⟨x,hx,k⟩ := hit_iff.mp ha
  have c : ¬hit (A p) (cut a X).1 := by
    intro e
    obtain ⟨v,hv,v'⟩ := hit_iff.mp e
    have va : a v = 0 := hv.2
    exact hp (hit_iff.mpr ⟨v,hv.1,by simp [prepend,va,v']⟩)
  intro e
  obtain ⟨v,hv,v'⟩ := hit_iff.mp e
  have w : v+a v • x ∈ (cut a X).2 :=
    ⟨X.2.add_mem hv (X.2.smul_mem _ (hX hx)),by simp [k,double]⟩
  have j : prepend a A (b,p) x = 0 := miss hp hx
  have l : prepend a A (b,p) (v+a v • x) = 1 := by simp [j,v']
  have ra : a (v+a v • x) = 0 := w.2
  exact h p c (hit_iff.mpr ⟨_,w,by simpa [prepend,ra] using l⟩)

omit [Fintype D] [Finite E] in
lemma flat_missed {a : Form E} (ha : missed a X) (hX : X.1 ≤ X.2)
    (h : flat A X) : flat (prepend a A) X := by
  rintro ⟨b,p⟩ hp e
  obtain ⟨v,hv,v'⟩ := hit_iff.mp e
  have va : a v = 0 := miss ha hv
  apply h p _ (hit_iff.mpr ⟨v,hv,by simpa [prepend,va] using v'⟩)
  intro e
  obtain ⟨x,hx,x'⟩ := hit_iff.mp e
  have xa : a x = 0 := miss ha (hX hx)
  exact hp (hit_iff.mpr ⟨x,hx,by simp [prepend,xa,x']⟩)

def volume : ℕ → ℝ
  | 0 => 1
  | n+1 => den n * volume n

lemma volume_pos (d : ℕ) : 0 < volume d := by
  induction d with
  | zero => exact one_pos
  | succ d ih => exact mul_pos (den_pos _) ih

def Success (E D : Type) [AddCommGroup E] [Module F E] [Finite E]
    [AddCommGroup D] [Module F D] [Fintype D] (d : ℕ) :=
  ∀ U : Space E, Module.finrank F U = d →
    volume d ≤ 𝔼 A : D →ₗ[F] Form E, ind (full A U)

lemma step (h : Success E D d) : Success E (F × D) (d+1) := by
  intro U hU
  rw [average,volume,den,← prob_hit hU,Finset.expect_mul]
  apply mean_le
  intro a
  by_cases ha : hit a U
  · rw [show ind (hit a U) = 1 by simp [ind,ha],one_mul]
    refine (h _ (rank_cut ha hU)).trans (mean_le fun A => ?_)
    by_cases e : full A (U ⊓ a.ker)
    · simp [ind,e,full_prepend ha e]
    simp [ind,e]; split <;> norm_num
  rw [show ind (hit a U) = 0 by simp [ind,ha],zero_mul]
  exact mean_nonneg _ fun _ => by unfold ind; split <;> norm_num

omit [Fintype D] in
private lemma swap (p : F × D) (hp : p ≠ 0) :
    ∃ e : (F × D) ≃ₗ[F] (F × D), e p = (1,0) := by
  obtain ⟨f,hf⟩ : ∃ f : Form (F × D), f p = 1 ∧ f (1,0) = 1 := by
    rcases (show ∀ x : F, x=0 ∨ x=1 by decide) p.1 with h|h
    · have he : p.2 ≠ 0 := fun g => hp (Prod.ext h g)
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F he
      exact ⟨LinearMap.id.coprod f,by simp [h,hf]⟩
    exact ⟨LinearMap.fst _ _ _,h,rfl⟩
  let k : F × D := p+(1,0)
  let g : F × D →ₗ[F] F × D := LinearMap.id + f.smulRight k
  have z : f k = 0 := by simp [k,hf,double]
  have i : Function.Involutive g := by
    intro x
    simp [g,z,add_assoc,double]
  exact ⟨⟨g,g,i,i⟩,show g p = _ by simp [g,k,hf,← add_assoc,double]⟩

lemma chance (h : Success E D d) (hd : Dims d X) {p : F × D} (hp : p ≠ 0) :
    1/2^(d+1)*volume d ≤ 𝔼 B : F × D →ₗ[F] Form E, ind (label B p X) := by
  obtain ⟨e,he⟩ := swap p hp
  let t : (F × D →ₗ[F] Form E) ≃ (F × D →ₗ[F] Form E) :=
    ⟨fun B => B.comp e.toLinearMap,fun B => B.comp e.symm.toLinearMap,
      fun B => LinearMap.ext fun _ => by simp,fun B => LinearMap.ext fun _ => by simp⟩
  have eq (B : F × D →ₗ[F] Form E) : label B (1,0) X ↔ label (t B) p X := by
    have a : full (t B) X.2 ↔ full B X.2 := by
      refine ⟨fun u r hr => ?_,fun u r hr => u (e r) ((map_ne_zero_iff e e.injective).mpr hr)⟩
      simpa [t] using u (e.symm r) ((map_ne_zero_iff e.symm e.symm.injective).mpr hr)
    rw [label,label,a,show t B p = B (1,0) by simp [t,he]]
  rw [← Fintype.expect_equiv t (fun B => ind (label B (1,0) X)) _ (fun B => by rw [eq]),
    average]
  have v : 1/2^(d+1) = 𝔼 a : Form E, ind (¬hit a X.1 ∧ hit a X.2) := by
    have k (a : Form E) : ind (¬hit a X.1 ∧ hit a X.2) = ind (¬hit a X.1) - ind (¬hit a X.2) := by
      by_cases g : hit a X.1
      · simp [ind,g,g.mono hd.1]
      by_cases x : hit a X.2 <;> simp [ind,x,g]
    simp_rw [k,Finset.expect_sub_distrib,prob_miss hd.2.1,prob_miss hd.2.2,pow_succ]
    ring
  rw [v,Finset.expect_mul]
  refine mean_le fun a => ?_
  by_cases k : ¬hit a X.1 ∧ hit a X.2
  · rw [show ind (¬hit a X.1 ∧ hit a X.2) = 1 by simp [ind,k],one_mul]
    refine (h _ (rank_cut k.2 hd.2.2)).trans (mean_le fun A => ?_)
    by_cases j : full A (X.2 ⊓ a.ker)
    · have g : label (prepend a A) (1,0) X := ⟨full_prepend k.2 j,by simpa [prepend] using k.1⟩
      simp [ind,j,g]
    simp [ind,j]; split <;> norm_num
  rw [show ind (¬hit a X.1 ∧ hit a X.2) = 0 by simp [ind,k],zero_mul]
  exact mean_nonneg _ fun _ => by unfold ind; split <;> norm_num

end Shannon.Layer.Active.Normal
