module

public import Shannon.SunDirect
public import Shannon.SunComparisons
public import Shannon.SunBlocks
public import Shannon.SunProductA26

@[expose] public section

/-!
# A strict lower bound for sunflower capacity

The inequalities hold for a common valuation and a single set of contacts.
Add them to the log inequality from a hypothetical upper bound, with
multiplicity 10¹⁸. Even after allowing for every residual coefficient,
the sum is strictly positive. This contradicts the upper bound.
-/

namespace Shannon.Flower
namespace Wide.Certificate
open Shannon.Flower.Stream

def combined : Subtotal samples :=
  (Direct.total.add Comparisons.total).add (Blocks.total.add PartA26.total)

end Wide.Certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
theorem record : 1.58629136 < capacity S2 := by
  rw [show (1.58629136 : ℝ) = 9914321 / 6250000 by norm_num]
  apply Wide.lower Wide.Certificate.combined.property (10 ^ 18) (by decide) (by decide) (by norm_num)
  decide +kernel

end Shannon.Flower
