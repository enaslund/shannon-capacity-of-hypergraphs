module

public import Shannon.AdmRuleData
public import Shannon.AdmData

@[expose] public section

/-!
# A strict lower bound on the admissible capacity

The finite calculation uses checked partition rules, a log-tangent
bound for every comparison and a final bound on the residual linear form.
-/

namespace Shannon.Adm.Partition
open Certificate

def catalog : Catalog := ⟨quads,rules,merges⟩

set_option maxHeartbeats 80000000 in
theorem record : 1.928068742663274760795450236140 < capacity (Ak 2) :=
  lower samples catalog rows tests (by decide +kernel)

end Shannon.Adm.Partition
