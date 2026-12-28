module

public import Shannon.AxialMasksG

@[expose] public section

/-!
# A strict lower bound for the capset capacity

The 738 comparisons use a common valuation. There are 12 pairs of
ordered arms on the binary extension and 20 on the weighted ternary
extension. The 18 parity products use 17,156 instructions in total.

Each subtotal in this proof has been translated to `origin`. The
final inequality charges the hypothetical upper bound on the
capacity with multiplier 10¹⁸.
-/

namespace Shannon.Axial
namespace Certificate
open Tangent (Bill)

def combined : Bill :=
  ((Local.result.plus Orders.result).plus
      (MasksA.result.plus MasksB.result)).plus
    ((MasksC.result.plus MasksD.result).plus
      (MasksE.result.plus
        (MasksF.result.plus MasksG.result)))

theorem verified : Checked origin combined :=
  ((Local.verified.plus Orders.verified).plus
      (MasksA.verified.plus MasksB.verified)).plus
    ((MasksC.verified.plus MasksD.verified).plus
      (MasksE.verified.plus
        (MasksF.verified.plus MasksG.verified)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem bound : (2245377:ℝ)/1000000 < capacity C3 := by
  apply lower_bound verified 1000000000000000000 (by decide) (by decide) (by norm_num)
  decide +kernel

end Certificate

theorem certificate_bound : 2.245377 < capacity C3 := by
  have h := Certificate.bound
  norm_num at h ⊢
  exact h

theorem record : 2.2453769 < capacity C3 :=
  lt_trans (by norm_num) certificate_bound

end Shannon.Axial
