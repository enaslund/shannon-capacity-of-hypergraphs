module

public import CompleteGraph.Tilt.Bound
public import CompleteGraph.Tilt.A7
public import CompleteGraph.Tilt.B7
public import CompleteGraph.Tilt.C7
public import CompleteGraph.Tilt.D7
public import CompleteGraph.Tilt.Branches
public import CompleteGraph.Tilt.Rotations
public import CompleteGraph.Tilt.Scalars
public import CompleteGraph.Tilt.LayersAndNest

@[expose] public section

/-!
# The weighted Solstice estimate

Each subtotal comes from the payment lists in the cap-set and sunflower
formalization. The final comparison checks the cancellation of the
auxiliary columns and the error allowance for every remaining column.
-/

namespace Shannon.Complete.Tilt
open Flower.Wide Flower.Stream Flower.Wide.Certificate

def combined : Bill :=
  ((A7.total.add B7.total).add (C7.total.add D7.total)).add
    ((Branches.total.add Rotations.total).add (Scalars.total.add LayersAndNest.total))

theorem combined_ok : Proved samples combined :=
  ((A7.total_ok.plus B7.total_ok).plus (C7.total_ok.plus D7.total_ok)).plus
    ((Branches.total_ok.plus Rotations.total_ok).plus (Scalars.total_ok.plus LayersAndNest.total_ok))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
theorem verified : Estimate := by
  apply close combined_ok
  decide +kernel

end Shannon.Complete.Tilt
