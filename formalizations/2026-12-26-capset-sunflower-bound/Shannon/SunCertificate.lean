module

public import Shannon.SunNestsB

@[expose] public section

/-!
# A strict lower bound for the sunflower capacity

Summing the seven checked subtotals gives an inequality for any one
valuation realizing the capacity. With coefficient 10¹⁸ on the alleged
upper bound, the lower estimate for that sum exceeds all rounding and
uncancelled coefficient allowances. All calculations of the strict
inequality use natural numbers.
-/

namespace Shannon.Flower
namespace Wide.Certificate
open Tangent (Bill)

def combined : Bill :=
  ((Short.result.plus Stars.result).plus (PathsA.result.plus PathsB.result)).plus
    ((PathsC.result.plus NestsA.result).plus NestsB.result)

theorem verified : Checked samples combined :=
  ((Short.verified.plus Stars.verified).plus (PathsA.verified.plus PathsB.verified)).plus
    ((PathsC.verified.plus NestsA.verified).plus NestsB.verified)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem bound :
    (15854705059680133164284897691985347436064:ℝ)/10000000000000000000000000000000000000000 < capacity S2 := by
  apply lower verified 1000000000000000000 (by decide) (by decide) (by norm_num)
  decide +kernel

end Wide.Certificate

theorem record : 1.5854705059680133164284897691985347436064 < capacity S2 := by
  have h := Wide.Certificate.bound
  norm_num at h ⊢
  exact h

end Shannon.Flower
