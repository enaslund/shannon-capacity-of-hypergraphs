module

public import Shannon.ContactRows
public import Shannon.TritOrders
public import Shannon.Polar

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

/-- Lower price of the ternary quotient at the reserved position. -/
def Polar.price (b : Book) (i : ℕ) (a c : Price) :=
  (support b i (N 140*a + N 52*c) (N 132*a + N 28*c) +
    N 12*a*Price.direct (ref b) 2) * Price.inverse (ref b) 3 ^ 6

theorem Polar.valid (b : Book) (M : Market) (i : ℕ) (a c : Price) (u v : ℝ)
    (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (Polar.price b i a c) (K M.V u u v) := by
  have g := ((M.num b (by decide : 0 < 140)).mul ha).add ((M.num b (by decide : 0 < 52)).mul hc)
  have h := ((M.num b (by decide : 0 < 132)).mul ha).add ((M.num b (by decide : 0 < 28)).mul hc)
  have d := ((M.num b (by decide : 0 < 12)).mul ha).mul (M.continuation b)
  apply (((g.support h i).add d).mul ((M.gammaInv b).pow 6)).mono
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (pow_pos (M.gamma b).pos 6)]
  push_cast
  exact Polar.bound ha.pos hc.pos M.V

inductive Row where
  | basic (r : LocalRow)
  | tilt (i : ℕ) (is : List ℕ)
  | axes (i : ℕ) (r : Axes.Roots) (l : Axes.Lines) (ls : List Axes.Round)
  | shadow (i : ℕ) (r : Axes.Roots) (l : Axes.Lines) (ls : List Axes.Round)
  | chain (f : Chains.Plan) (program : List ℕ) (l : Chains.Last)
  | trit (f : Chains.Plan) (program : List ℕ) (l : Chains.Last)

variable (b : Book)

def Row.price : Row → Price
  | .basic r => LocalRow.price b r
  | .tilt i is => Tilt.row b i is
  | .axes i j l ls => Axes.row b i j l ls
  | .shadow i j l ls => Axes.shadow b i j l ls
  | .chain f program l => Chains.row b f program l
  | .trit f program l => Chains.Trit.row b f (Polar.price b) program l

theorem Row.valid (M : Market) (r : Row) : M.Valid b (r.price b) 1 := by
  cases r with
  | basic r => exact LocalRow.valid b M r
  | tilt i is => exact Tilt.valid b M i is
  | axes i j l ls => exact Axes.valid b M i j l ls
  | shadow i j l ls => exact Axes.shadow_ok b M i j l ls
  | chain f program l => exact Chains.valid b f M program l
  | trit f program l => exact Chains.Trit.valid b f (Polar.price b) M (Polar.valid b M) program l

theorem lower_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 9/4)
    (l : List (ℕ × Row)) (check : (total b (Row.price b) l n d).wins = true) :
    (n:ℝ)/d < capacity C3 := by
  by_contra! he
  obtain ⟨M⟩ := market (he.trans high)
  exact M.contradiction b _ hn hd check (Row.valid b M) (M.gamma b) he

end Shannon.Axial
