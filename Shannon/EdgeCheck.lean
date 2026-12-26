module

public import Shannon.EdgeChecks.Batch0
public import Shannon.EdgeChecks.Batch1
public import Shannon.EdgeChecks.Batch2
public import Shannon.EdgeChecks.Batch3
public import Shannon.EdgeChecks.Batch4

public section
namespace Shannon.Edge
open AdmCircuit

private theorem checkSplit {l : List Block}
    (first : (l.take 16).all (correct witness.1) = true)
    (rest : (l.drop 16).all (correct witness.1) = true) :
    l.all (correct witness.1) = true := by
  rw [← List.take_append_drop 16 l, List.all_append, first, rest]
  rfl

theorem blocks_ok : witness.2.all (correct witness.1) = true :=
  checkSplit batch0 (checkSplit batch1 (checkSplit batch2 (checkSplit batch3 batch4)))

end Shannon.Edge
