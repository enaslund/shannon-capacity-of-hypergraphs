module

public import Shannon.Composite41
public import Shannon.Composite47

/-! Chaining alternate rows limits the number of concurrent large checks to two. -/

@[expose] public section

namespace Shannon.Row.Composite

theorem rows [regime : Policy] :
    profile.beginSplit.Rows false false ∧ profile.endSplit.Rows false true := by
  have v9 := group0.join group9 (by decide +kernel)
  have v14 := v9.join group14 (by decide +kernel)
  have v19 := v14.join group19 (by decide +kernel)
  have v22 := v19.join group22 (by decide +kernel)
  have v26 := v22.join group26 (by decide +kernel)
  have v31 := v26.join group31 (by decide +kernel)
  have v36 := v31.join group36 (by decide +kernel)
  have v41 := v36.join group41 (by decide +kernel)
  have v47 := v41.join group47 (by decide +kernel)
  exact Dual.rows v47 (by decide +kernel) (by decide +kernel)

end Shannon.Row.Composite
