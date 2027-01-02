module

public import Corners.Grid
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # A finite group on d generators embeds into the d-torus -/

public section
namespace Corners
open Set

/-- Evaluate a nondegenerate pairing on the given generators. -/
lemma embed {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ}
    {s : Fin d → G} (hs : AddSubgroup.closure (range s) = ⊤) :
    ∃ j : G →+ Torus d, Function.Injective j := by
  classical
  obtain ⟨ι,_,m,hm,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have : ∀ i, NeZero (m i) := fun i => ⟨(zero_lt_one.trans (hm i)).ne'⟩
  let f := e.trans (DirectSum.addEquivProd _)
  let b (x : G) : G →+ UnitAddCircle := AddMonoidHom.mk'
    (fun y => ∑ i, ZMod.toAddCircle (f x i * f y i)) (by
      intro y z; simp [mul_add,Finset.sum_add_distrib])
  let j : G →+ Torus d := AddMonoidHom.mk' (fun x i => b x (s i)) (by
    intro x y
    funext i
    simp [b,add_mul,Finset.sum_add_distrib])
  refine ⟨j,(injective_iff_map_eq_zero j).mpr ?_⟩
  intro x hx
  have h : ⊤ ≤ (b x).ker := by
    rw [← hs,AddSubgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (congrFun hx i)
  apply f.injective
  rw [map_zero]
  funext i
  let y : (i : ι) → ZMod (m i) := Pi.single i 1
  have hy : b x (f.symm y) = 0 := AddMonoidHom.mem_ker.mp (h (AddSubgroup.mem_top _))
  change ∑ k, ZMod.toAddCircle (f x k * f (f.symm y) k) = 0 at hy
  rw [f.apply_symm_apply,Finset.sum_eq_single i] at hy
  · apply ZMod.toAddCircle_injective (m i)
    simpa [y] using hy
  · intro k _ hki
    simp [y,Pi.single_eq_of_ne hki]
  · simp

end Corners
