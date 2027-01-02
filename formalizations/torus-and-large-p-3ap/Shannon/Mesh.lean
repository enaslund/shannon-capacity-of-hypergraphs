module

public import Shannon.Values
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Consecutive residues as a finite alphabet -/

namespace Shannon
open Finset Set MeasureTheory intervalIntegral

def segment (m n : ℕ) : Graph where
  Letter := Fin n
  H i j k := P m i.val j.val k.val
  diag _ := rfl

variable {m n : ℕ}

lemma segment_read (a : ZMod m) (i j k : Fin n) :
    a + i.val + (a + k.val) = a + j.val + (a + j.val) ↔ (segment m n).H i j k := by
  rw [add_add_add_comm, add_add_add_comm a (j.val : ZMod m)]
  exact add_right_inj _

lemma segment_value [NeZero m] (V : Valuation) (n : ℕ) (a : ZMod m) :
    V.val (segment m n) = V.Vset (arc m n a) := by
  let f : Fin n → arc m n a := fun i => ⟨_, i, rfl⟩
  have h (x : arc m n a) : ∃ i : Fin n, a + i.val = x.val := x.property
  choose g hg using h
  refine V.eq (G := segment m n) (F := restrict (arc m n a)) (f := f) (g := g)
    (fun i j k => (segment_read a i j k).mp) ?_
  intro x y z e
  have ht := (segment_read a _ _ _).mpr e
  rw [hg x,hg z,hg y] at ht
  exact ht

namespace Mesh

abbrev LocalInt (f : ℝ → ℝ) := ∀ a b : ℝ, IntervalIntegrable f volume a b

end Mesh
end Shannon
