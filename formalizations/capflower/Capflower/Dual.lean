module

public import Capflower.Products
public import Capflower.ParityProgram

@[expose] public section

/-!
# The finite certificate

The three kinds of auxiliary row follow from supporting lines,
product projections and parity comparisons. The last kind uses
the normalized cube under the assumption d(g)c ≤ 1.
Each row contributes an affine inequality in the same log coordinates.
The final test subtracts the rounding cost and pays for all residual
coefficients before reporting a contradiction.
-/

namespace Shannon.Capflower
open Tensor Target Tangent Axial

inductive Row where
  | loY (i : ℕ)
  | contact (i j : ℕ)
  | slope (i : ℕ)
  | uniform (j : ℕ)
  | trit (i j : ℕ)
  | parity (d : Masks.Table) (steps : List Masks.Instruction)
  | quad (i j k l q s t : ℕ)
  | cube (i : ℕ)

variable (b : Book)

def Row.price : Row → Price
  | .loY i => Grid.rest grid i * IY b i
  | .contact i j => support b j (X b i) (Y b i)
  | .slope i => line b 1 (X b i) (Y b i)
  | .uniform j => triple b j (Price.inverse (ref b) 3) (Price.inverse (ref b) 3)
  | .trit i j => triple b j (TA b i) (TB b i)
  | .parity d ss => Masks.price b d ss
  | .quad i j k l q s t => quadRow b i j k l q s t
  | .cube i => cubePrice b i

theorem Row.valid (M : Market) (r : Row) : M.Valid b (r.price b) 1 := by
  cases r with
  | loY i =>
    apply ((M.other b i).mul (M.iy b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).yp]
    exact (M.t i).py
  | contact i j => exact ((M.x b i).support (M.y b i) j).mono (M.t i).unit.le
  | slope i => exact (line_ok b M 1 (M.x b i) (M.y b i)).mono (M.t i).unit.le
  | uniform j =>
    apply (triple_ok b M j (M.gammaInv b) (M.gammaInv b)).mono
    have h := Trit.scale M.V (M.gammaInv b).pos.le 1 1 1
    have e : K M.V 1 1 1 = M.V.val cap := ternary.eq M.V ⟨0,one_pos⟩
    rw [mul_one,e,inv_mul_cancel₀ (M.gamma b).pos.ne'] at h
    exact h.le
  | trit i j => exact (triple_ok b M j (M.trA b i) (M.trB b i)).mono (M.tr i).unit.le
  | parity d ss => exact Masks.valid b M d ss
  | quad i j k l q s t => exact quadRow_ok b M i j k l q s t
  | cube i => exact cubePrice_valid M b i

theorem exclude (l : List (ℕ × Row))
    (done : (batch (Row.price b) l).wins = true)
    (V : Global cf) : 1 < d (V.val cap) * V.val cf := by
  by_contra! he
  obtain ⟨M⟩ := market V he
  exact Bill.Sound.no_win (M.bounded b) (M.cost b _ (Row.valid b M) l) done

end Shannon.Capflower
