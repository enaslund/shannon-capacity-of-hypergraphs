module

public import Shannon.ContactRows
public import Shannon.SignedRows

@[expose] public section

/-!
# Combining the lower bounds

Each row evaluates to a positive expression bounded above by 1.
The extra row for the capacity is conditional on the negation of the
desired conclusion. A positive total after the rounding allowances
and the residual coefficients have been paid rules out this case.
-/

namespace Shannon.Axial
open Tensor Target Tangent

inductive Row where
  | basic (r : LocalRow)
  | tilt (i : ℕ) (is : List ℕ)
  | axes (i : ℕ) (r : Axes.Roots) (l : Axes.Lines) (ls : List Axes.Round)
  | chain (f : Chains.Plan) (program : List ℕ) (l : Chains.Last)

variable (b : Book)

def Row.price : Row → Price
  | .basic r => LocalRow.price b r
  | .tilt i is => Tilt.row b i is
  | .axes i j l ls => Axes.row b i j l ls
  | .chain f program l => Chains.row b f program l

theorem Row.valid (M : Market) (r : Row) : M.Valid b (r.price b) 1 := by
  cases r with
  | basic r => exact LocalRow.valid b M r
  | tilt i is => exact Tilt.valid b M i is
  | axes i j l ls => exact Axes.valid b M i j l ls
  | chain f program l => exact Chains.valid b f M program l

theorem lower_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 9/4)
    (l : List (ℕ × Row)) (check : (total b (Row.price b) l n d).wins = true) :
    (n:ℝ)/d < capacity C3 := by
  by_contra! he
  obtain ⟨M⟩ := market (he.trans high)
  exact M.contradiction b _ hn hd check (Row.valid b M) (M.gamma b) he

end Shannon.Axial
