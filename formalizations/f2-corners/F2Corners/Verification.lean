module

public import F2Corners.Data

/-!
# Checking the support

The first check covers all 96³ triples, including triples whose
colors do not add up. The second checks tightness and color addition
on the given rows. The third checks the order used for the joint counts.
-/

@[expose] public section
namespace F2Corners.Certificate

set_option maxHeartbeats 80000000
set_option maxRecDepth 30000

theorem valid_prices : ∀ t, prices.ValidAt t := by
  apply valid
  intro q
  fin_cases q <;> decide +kernel

theorem admissible_rows : rows.all (admissible prices) := by decide +kernel

theorem distinct_rows : rows.Pairwise (fun a b => row a ≠ row b) :=
  distinct (by decide +kernel)

theorem support : Colored (word rows) pigment ∧ ∀ n, Rigid (rep n (word rows)) :=
  properties prices rows valid_prices admissible_rows

end F2Corners.Certificate
