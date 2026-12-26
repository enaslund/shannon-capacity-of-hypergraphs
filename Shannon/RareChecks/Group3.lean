module

public import Shannon.RareChecks.Words

public section
namespace Shannon.Layer.Active.Rare

set_option maxHeartbeats 12000000 in
theorem group3 : validGroup 3 := by
  unfold validGroup
  iterate 16
    refine Fin.forall_fin_succ.mpr ⟨by decide +kernel, ?_⟩
  exact fun n => Fin.elim0 n

end Shannon.Layer.Active.Rare
