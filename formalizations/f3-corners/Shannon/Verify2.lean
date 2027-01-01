module

public import Shannon.Data2

/-!
Check the joint table in four blocks, then the three individual
tables. For the price bound, each sign at each abscissa gives a
separate kernel calculation covering all twenty ordinates.
-/

public section
namespace Shannon.TernaryCorner.Data.Group2
open Quad Scheme Fold

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000000

private theorem valid : scheme.Valid 2 := by
  refine ⟨⟨valid_of_checks _ _ 4 (by decide +kernel) ?_, by decide +kernel⟩,
    ?_, by decide +kernel⟩
  · intro k
    fin_cases k <;> decide +kernel
  · intro j
    fin_cases j <;> exact
      ⟨valid_of_checks _ _ 1 (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem certified : scheme.Certified 2 lower := by
  refine ⟨valid, ?_⟩
  rintro ⟨x,b⟩
  fin_cases x <;> cases b <;> decide +kernel

end Shannon.TernaryCorner.Data.Group2
