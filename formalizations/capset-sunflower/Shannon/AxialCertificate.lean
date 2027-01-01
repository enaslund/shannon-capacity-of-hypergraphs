module

public import Shannon.AxialMasks10

@[expose] public section

/-!
# A strict lower bound for the capset capacity

The 1,007 comparisons share one valuation and one reference point.
They include 66 parity constructions with 376,703 paired instructions.
Each of the 71 batches certifies one subtotal. We add these and the
inequality that would follow from Θ(C₃) ≤ 2.24540232.
-/

namespace Shannon.Axial
namespace Certificate

def combined : Certified reference := combine reference [
  Local.part, Sections.part, Signed01.part, Signed02.part, Signed03.part, Signed04.part,
  Signed05.part, Signed06.part, Signed07.part, Orders.part, Weights.part, Masks01.part,
  Masks02.part, Masks03.part, Masks04.part, Masks05.part, Masks06.part, Masks07.part, Masks08.part,
  Masks09.part, Masks10.part, Masks11.part, Masks12.part, Masks13.part, Masks14.part, Masks15.part,
  Masks16.part, Masks17.part, Masks18.part, Masks19.part, Masks20.part, Masks21.part, Masks22.part,
  Masks23.part, Masks24.part, Masks25.part, Masks26.part, Masks27.part, Masks28.part, Masks29.part,
  Masks30.part, Masks31.part, Masks32.part, Masks33.part, Masks34.part, Masks35.part, Masks36.part,
  Masks37.part, Masks38.part, Masks39.part, Masks40.part, Masks41.part, Masks42.part, Masks43.part,
  Masks44.part, Masks45.part, Masks46.part, Masks47.part, Masks48.part, Masks49.part, Masks50.part,
  Masks51.part, Masks52.part, Masks53.part, Masks54.part, Masks55.part, Masks56.part, Masks57.part,
  Masks58.part, Masks59.part, Masks60.part]

end Certificate

/-- The Shannon capacity of the ternary zero-sum relation. -/
theorem record : 2.24540232 < capacity C3 := by
  rw [show (2.24540232 : ℝ) = 224540232 / 100000000 by norm_num]
  apply lower_bound Certificate.combined (10^18) (by decide) (by decide) (by norm_num)
  decide +kernel

end Shannon.Axial
