module

public import Shannon.SunProductA21
public import Shannon.SunProductB21
public import Shannon.SunProductC20
public import Shannon.SunProductD21
public import Shannon.SunBalance
public import Shannon.SunOuter
public import Shannon.SunRelays
public import Shannon.SunNestedRight

@[expose] public section

/-!
# A strict lower bound for sunflower capacity

All eight subtotals use the same valuation and contacts. Add the
comparison from a hypothetical upper bound with coefficient 10¹⁸.
After accounting for every remaining log coefficient, the lower
estimate is strictly positive.
-/

namespace Shannon.Flower
namespace Wide.Certificate
open Shannon.Flower.Stream

def combined : Bill :=
  (((PartA21.total.add PartB21.total).add (PartC20.total.add PartD21.total)).add ((Balance.total.add Outer.total).add (Relays.total.add NestedRight.total)))

theorem verified : Checked samples combined :=
  (((PartA21.total_checked.plus PartB21.total_checked).plus (PartC20.total_checked.plus PartD21.total_checked)).plus ((Balance.total_checked.plus Outer.total_checked).plus (Relays.total_checked.plus NestedRight.total_checked)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
theorem bound : (158627520998283678947690703086481:ℝ)/100000000000000000000000000000000 < capacity S2 := by
  apply lower verified 1000000000000000000 (by decide) (by decide) (by norm_num)
  decide +kernel

end Wide.Certificate

theorem record : 1.58627520998283678947690703086481 < capacity S2 := by
  have h := Wide.Certificate.bound
  norm_num at h ⊢
  exact h

end Shannon.Flower
