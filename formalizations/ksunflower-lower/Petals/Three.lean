module

public import Petals.Capacity
public import Shannon.Products
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Compatibility with the ternary relation on two letters -/

@[expose] public section
namespace Shannon.Petals
open Finset

theorem sf_three_iff : ∀ x : Fin 3 → Bool, SF 3 x ↔
    S2 (if x 0 then 1 else 0) (if x 1 then 1 else 0) (if x 2 then 1 else 0) := by
  unfold SF S2
  decide +kernel

theorem three : thetaSF 3 = capacity S2 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,1,by decide,_,frac_code (frac_singleton 3 fun _ => true),rfl⟩
    rintro _ ⟨n,hn,A,hA,rfl⟩
    apply le_csSup (rates_bounded (H := S2) (by unfold S2; decide))
    refine ⟨n,hn,A,inferInstance,fun x t => if x.val t then 1 else 0,?_,by simp⟩
    intro i j l h
    let x : Fin 3 → A := ![i,j,l]
    have e := hA (fun a => (x a).val) (fun a => (x a).property)
      fun t => (sf_three_iff _).mpr (h t)
    exact ⟨Subtype.ext (e 0 1),Subtype.ext (e 1 2)⟩
  apply capacity_le (theta_pos 3).le
  intro n hn ι _ w hw
  suffices (Fintype.card ι : ℝ) ≤ thetaSF 3 ^ Fintype.card (Fin n) by simpa
  apply index_bound (α := Fin n) (by simpa) (by decide) (fun i t => decide (w i t = 1))
  intro x h a b
  have read : ∀ y : Fin 3 → Fin 2, SF 3 (fun i => decide (y i = 1)) → S2 (y 0) (y 1) (y 2) := by
    unfold SF S2
    decide +kernel
  obtain ⟨h₁,h₂⟩ := hw (x 0) (x 1) (x 2) fun t => read (fun i => w (x i) t) (h t)
  have same (i : Fin 3) : x i = x 2 := by fin_cases i <;> simp [h₁,h₂]
  exact (same a).trans (same b).symm

end Shannon.Petals
