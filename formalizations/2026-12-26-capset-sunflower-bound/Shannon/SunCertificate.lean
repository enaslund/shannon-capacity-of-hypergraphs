module

public import Shannon.FlowerGeometry
public import Shannon.SunLayouts

@[expose] public section

/-!
# A strict lower bound for the sunflower capacity

Each of the 15 subtotals applies to the same valuation. Adding them
and charging a hypothetical upper bound with coefficient 10¹⁸ gives
a contradiction by a strict comparison of integers.
-/

namespace Shannon.Flower
namespace Wide.Certificate
open Tangent (Bill)

def combined : Bill :=
  (((Short.result.plus Products.result).plus
      (RelayA.result.plus RelayB.result)).plus
    ((RelayC.result.plus RelayD.result).plus
      (RelayE.result.plus RelayF.result))).plus
    (((RelayG.result.plus RelayH.result).plus
      (RelayI.result.plus RelayJ.result)).plus
    ((Layers.result.plus Tiles.result).plus Nested.result))

theorem verified : Checked samples combined :=
  (((Short.verified.plus Products.verified).plus
      (RelayA.verified.plus RelayB.verified)).plus
    ((RelayC.verified.plus RelayD.verified).plus
      (RelayE.verified.plus RelayF.verified))).plus
    (((RelayG.verified.plus RelayH.verified).plus
      (RelayI.verified.plus RelayJ.verified)).plus
    ((Layers.verified.plus Tiles.verified).plus Nested.verified))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem bound :
    (1586054912365:ℝ)/1000000000000 < capacity S2 := by
  apply lower geometry verified 1000000000000000000 (by decide) (by decide) (by norm_num)
  decide +kernel

end Wide.Certificate

theorem certificate_bound : 1.586054912365 < capacity S2 := by
  have h := Wide.Certificate.bound
  norm_num at h ⊢
  exact h

theorem record : 1.5860541 < capacity S2 :=
  lt_trans (by norm_num) certificate_bound

end Shannon.Flower
