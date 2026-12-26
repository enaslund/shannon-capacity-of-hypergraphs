module

public import Shannon.ActiveRows

@[expose] public section

/-! # A basis for the plane at each flag of lower dimension one -/

noncomputable section
namespace Shannon.Layer.Active.Rare
open Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {X : Flag E} {U : Space E} {x y z : E}

def gen (T : Space E) : E := ext (⊥,T)

lemma at_line (h : Module.finrank F U = 1) : Dims 0 (⊥,U) :=
  ⟨bot_le,finrank_bot _ _,h⟩

lemma basis (h : Module.finrank F U = 1) :
    gen U ∈ U ∧ gen U ≠ 0 ∧ adjoin ⊥ (gen U) = U :=
  ⟨(at_line h).ext.1,(at_line h).ext.2,(at_line h).adjoin⟩

lemma members (h : Module.finrank F U = 1) (hx : x ∈ U) : x=0 ∨ x=gen U := by
  rw [← (basis h).2.2] at hx
  rcases cases_mem hx with hx|⟨v,hv,rfl⟩
  · exact .inl hx
  · right; rw [show v=0 from hv,zero_add]

lemma outside (h : Dims 1 X) : ext X ∉ adjoin ⊥ (gen X.1) := by
  rw [(basis h.2.1).2.2]; exact h.ext.2

lemma plane (h : Dims 1 X) (hu : x ∈ X.2) :
    x=0 ∨ x=gen X.1 ∨ x=ext X ∨ x=gen X.1+ext X := by
  rw [← h.adjoin] at hu
  rcases cases_mem hu with hu|⟨v,hv,rfl⟩
  · exact (members h.2.1 hu).imp_right Or.inl
  rcases members h.2.1 hv with rfl|e
  · exact .inr (.inr (.inl (zero_add _)))
  · exact .inr (.inr (.inr (by rw [e])))

lemma common_basis (h : Dims 1 (U,adjoin U x)) :
    ext (U,adjoin U x) = x ∨ ext (U,adjoin U x) = gen U+x := by
  rcases cases_mem (x := x) (T := U) h.ext.1 with hx|⟨v,hv,e⟩
  · exact (h.ext.2 hx).elim
  rcases members h.2.1 hv with h'|h'
  · exact .inl (by rw [e,h',zero_add])
  · exact .inr (by rw [e,h'])


lemma cycle_basis (h : Dims 1 (pair U x y)) (h' : Dims 1 (pair U y z)) :
    gen (adjoin U x) = x := by
  have nt : U ≠ adjoin U x := by
    intro e
    have hs : adjoin (adjoin U x) y ≤ adjoin U y := by rw [← e]
    have he := Submodule.finrank_mono hs
    have hu : Module.finrank F (adjoin (adjoin U x) y) = 2 := h.2.2
    have hv : Module.finrank F (adjoin U y) = 1 := h'.2.1
    rw [hu,hv] at he
    contradiction
  have hn : x ≠ 0 := by
    intro hx
    exact nt (le_antisymm (le_adjoin _ _) (adjoin_le le_rfl (hx.symm ▸ U.zero_mem)))
  exact ((members h.2.1 (here U x)).resolve_left hn).symm

end Shannon.Layer.Active.Rare

