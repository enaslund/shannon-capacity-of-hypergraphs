module

public import Shannon.AxialMasks55

@[expose] public section

/-!
# A strict lower bound for the capset capacity

The 1,026 comparisons use a common valuation. There are 25 pairs of
ordered arms on the binary extension and 60 on the weighted ternary
extension. The 61 parity products use 314,498 paired instructions in total.

Each subtotal in this proof has been translated to `origin`. The
final inequality charges the hypothetical upper bound on the
capacity with multiplier 10¹⁸.
-/

namespace Shannon.Axial
namespace Certificate
open Tangent (Bill)

def combined : Bill :=
  (((((Local.result.plus Sections.result).plus
            (Signed01.result.plus Signed02.result)).plus
          ((Signed03.result.plus Signed04.result).plus
            (Signed05.result.plus Signed06.result))).plus
        (((Orders.result.plus Weights01.result).plus
            (Weights02.result.plus Masks01.result)).plus
          ((Masks02.result.plus Masks03.result).plus
            (Masks04.result.plus Masks05.result)))).plus
      ((((Masks06.result.plus Masks07.result).plus
            (Masks08.result.plus Masks09.result)).plus
          ((Masks10.result.plus Masks11.result).plus
            (Masks12.result.plus Masks13.result))).plus
        (((Masks14.result.plus Masks15.result).plus
            (Masks16.result.plus Masks17.result)).plus
          ((Masks18.result.plus Masks19.result).plus
            (Masks20.result.plus
              (Masks21.result.plus Masks22.result)))))).plus
    (((((Masks23.result.plus Masks24.result).plus
            (Masks25.result.plus Masks26.result)).plus
          ((Masks27.result.plus Masks28.result).plus
            (Masks29.result.plus Masks30.result))).plus
        (((Masks31.result.plus Masks32.result).plus
            (Masks33.result.plus Masks34.result)).plus
          ((Masks35.result.plus Masks36.result).plus
            (Masks37.result.plus Masks38.result)))).plus
      ((((Masks39.result.plus Masks40.result).plus
            (Masks41.result.plus Masks42.result)).plus
          ((Masks43.result.plus Masks44.result).plus
            (Masks45.result.plus Masks46.result))).plus
        (((Masks47.result.plus Masks48.result).plus
            (Masks49.result.plus Masks50.result)).plus
          ((Masks51.result.plus Masks52.result).plus
            (Masks53.result.plus
              (Masks54.result.plus Masks55.result))))))

theorem verified : Checked origin combined :=
  (((((Local.verified.plus Sections.verified).plus
            (Signed01.verified.plus Signed02.verified)).plus
          ((Signed03.verified.plus Signed04.verified).plus
            (Signed05.verified.plus Signed06.verified))).plus
        (((Orders.verified.plus Weights01.verified).plus
            (Weights02.verified.plus Masks01.verified)).plus
          ((Masks02.verified.plus Masks03.verified).plus
            (Masks04.verified.plus Masks05.verified)))).plus
      ((((Masks06.verified.plus Masks07.verified).plus
            (Masks08.verified.plus Masks09.verified)).plus
          ((Masks10.verified.plus Masks11.verified).plus
            (Masks12.verified.plus Masks13.verified))).plus
        (((Masks14.verified.plus Masks15.verified).plus
            (Masks16.verified.plus Masks17.verified)).plus
          ((Masks18.verified.plus Masks19.verified).plus
            (Masks20.verified.plus
              (Masks21.verified.plus Masks22.verified)))))).plus
    (((((Masks23.verified.plus Masks24.verified).plus
            (Masks25.verified.plus Masks26.verified)).plus
          ((Masks27.verified.plus Masks28.verified).plus
            (Masks29.verified.plus Masks30.verified))).plus
        (((Masks31.verified.plus Masks32.verified).plus
            (Masks33.verified.plus Masks34.verified)).plus
          ((Masks35.verified.plus Masks36.verified).plus
            (Masks37.verified.plus Masks38.verified)))).plus
      ((((Masks39.verified.plus Masks40.verified).plus
            (Masks41.verified.plus Masks42.verified)).plus
          ((Masks43.verified.plus Masks44.verified).plus
            (Masks45.verified.plus Masks46.verified))).plus
        (((Masks47.verified.plus Masks48.verified).plus
            (Masks49.verified.plus Masks50.verified)).plus
          ((Masks51.verified.plus Masks52.verified).plus
            (Masks53.verified.plus
              (Masks54.verified.plus Masks55.verified))))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem bound : (224540 : ℝ) / 100000 < capacity C3 := by
  apply lower_bound verified 1000000000000000000 (by decide) (by decide) (by norm_num)
  decide +kernel

end Certificate

theorem record : 2.24540 < capacity C3 := by
  have h := Certificate.bound
  norm_num at h ⊢
  exact h

end Shannon.Axial
