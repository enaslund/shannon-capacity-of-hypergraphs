module

public import Shannon.EdgeChecks.Witness

public section
namespace Shannon.Edge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem batch3 : ((witness.2.drop 48).take 16).all (correct witness.1) = true := by
  iterate 16
    refine checkHead (by decide +kernel) ?_
  rfl

end Shannon.Edge
