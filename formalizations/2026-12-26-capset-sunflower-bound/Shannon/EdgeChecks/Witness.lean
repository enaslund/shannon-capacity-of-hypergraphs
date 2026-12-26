module

public meta import Shannon.EdgeProgram
public import Shannon.EdgeProgram

@[expose] public section

/-!
# Signed-edge certificate

The elaborator proposes integer coefficients for small groups of tests.
Lean checks every proposal and the final strict comparison by reduction.
The soundness theorem works for every input, including erroneous data.
-/
namespace Shannon.Edge
open AdmCircuit

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

elab "edgeBlocks" : term => do
  let data := parse (include_str "../../data/C3.edge")
  let g := data.headD []
  let (trees, simple) := data.tail.partition fun r => r[1]? == some 3
  let chunks (n : ℕ) (xs : List (List ℕ)) :=
    (List.range ((xs.length+n-1)/n)).map fun i =>
      let rows := (xs.drop (i*n)).take n
      (rows, collect g rows)
  return Lean.toExpr (g, chunks 8 simple ++ chunks 4 trees)

noncomputable def witness : Grid × List Block := edgeBlocks

theorem checkHead {α : Type} {p : α → Bool} {a : α} {l : List α}
    (ha : p a = true) (hl : l.all p = true) : (a :: l).all p = true := by
  simp [ha, hl]

theorem checked : exceeds (payout witness.2) (floors witness.1) = true := by decide +kernel

end Shannon.Edge
