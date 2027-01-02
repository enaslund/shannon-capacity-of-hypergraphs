module

public import Shannon.Base
public import Shannon.Reduction
public import Shannon.GridOrders
public import Shannon.GridShell
public import Shannon.FiniteExamples
public import Shannon.PlaneExample
public import Shannon.ArcEstimates
public import Shannon.BlockPrices
public import Shannon.CompositeRows

public section
namespace Shannon

/-- Two successive bounds on the same system of prices, with separate
choices on the two lifts. -/
theorem split_rate : 0.584400 < @Alphabet.cost separate Alphabet.full :=
  Row.Composite.rate_of_rows (Row.Composite.rows (regime := separate))

theorem all_moduli (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.584400 * (m : ℝ) < capacity (P m) ∧
    0.5805185349 * (m : ℝ) + (if m % 4 = 1 then 0.216 else 0.272) ≤ capacity (P m) := by
  have hp : 0 < m := by omega
  have : NeZero m := ⟨hp.ne'⟩
  apply finite_corrections hm h
  intro _
  exact odd_witness_rate hm (by norm_num) split_rate

end Shannon
