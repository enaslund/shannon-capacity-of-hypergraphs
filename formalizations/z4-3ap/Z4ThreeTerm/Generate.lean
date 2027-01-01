module

/-!
# Generating binary matrices

The graph and grid certificates share these routines for packing entries
and computing right inverses. They produce data for the finite checks.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec.Numbers.Generate

def pack (k : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x t => x + (t <<< k)) 0

/-- Eliminate columns over the binary field. Carry the corresponding
input mask alongside each column to obtain preimages of the unit vectors.
The caller checks the resulting list against the original map. -/
def preimages (cols : List Nat) (k : Nat) : List Nat := Id.run do
  let mut pool := cols.zipIdx.map (fun (x, i) => (x, (2 : Nat) ^ i))
  let mut pivots : List (Nat × Nat) := []
  for j in [:k] do
    let p := (pool.find? (fun v => v.1.testBit j)).getD (0, 0)
    let clear : Nat × Nat → Nat × Nat := fun (x, u) =>
      if x.testBit j then (x ^^^ p.1, u ^^^ p.2) else (x, u)
    pool := pool.map clear
    pivots := p :: pivots.map clear
  return pivots.reverse.map Prod.snd

def inverse (d : Nat) (point : Nat → Nat) :=
  preimages ((List.range d).map fun i => point 0 ^^^ point (i + 1)) d

end Z4ThreeTerm.Rec.Numbers.Generate
