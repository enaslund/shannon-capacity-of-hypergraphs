module

public import Shannon.ActiveMass

@[expose] public section

/-! # Interfaces for the three prescribed selectors -/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags

def Select (V : Global cap) (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (d : ℕ) (p r : ℝ) : Prop :=
  ∃ (γ : Type) (_f : Fintype γ) (_n : Nonempty γ) (χ : γ → Space E → Prop),
    Marginal d χ p ∧ Valued V d χ r

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {V : Global cap} {d : ℕ} {g p r t : ℝ}

lemma Select.step (hs : Select V E d p r) (hg : Bound E V d g) :
    let x : ℝ := 1 / 2^(d+1)
    let t := (1-x)*(g+x*r/2)
    Bound E V (d+1) (A V (p*x^2/2) t t + (1-p)*x^2/2) := by
  obtain ⟨γ,f,n,χ,hp,hv⟩ := hs
  exact reduce hg hp hv

lemma Select.all (hs : Select V E d p r) : Uniform E V d r := by
  obtain ⟨γ,f,n,χ,hp,hv⟩ := hs
  exact hv.all

lemma Select.weaken (hs : Select V E d p r) (h : t ≤ r) : Select V E d p t := by
  obtain ⟨γ,f,n,χ,hp,hv⟩ := hs
  exact ⟨γ,f,n,χ,hp,hv.weaken h⟩

structure Ctx (V : Global cap) (E : Type) [AddCommGroup E] [Module F E] [Finite E] : Prop where
  seven : Select V E 0 (1-1/128) (Points.price V 7 0 /128)
  returns : ∀ {d : ℕ} {g t : ℝ}, Bound E V d g → Uniform E V (d+1) t →
    let x : ℝ := 1/2^(d+1)
    let a := (1-x)*x^2/2
    let b := (1-x)*(1+x/2)*g
    Select V E (d+1) (1-x/2+3*x^2/4-x^3/4)
      (A V a b b + x^3*(Points.price V 3 t/8))
  rare : ∀ {t : ℝ}, Uniform E V 1 t →
    let b := Points.price V 3 0/64 + K V (3/32+Points.price V 5 0/2048) (5/32) (1/256)
    Select V E 1 (3/4+3*(1/8)/8-(1/8)^2/8)
      (A V (7/64) b b + Points.price V 6 t /4096)

end Shannon.Layer.Active

