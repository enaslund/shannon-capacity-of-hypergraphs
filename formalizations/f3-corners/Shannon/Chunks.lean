module

public import Shannon.Check

@[expose] public section

/-!
# Reading the finite witnesses

A lookup selects one block of fixed-width fields. Branching on the
index keeps literal blocks shared during kernel reduction.
-/

namespace Shannon.TernaryCorner.Data

def cut (m : ℕ) (l r : ℕ → ℕ) (i : ℕ) := bif Nat.ble m i then r i else l i

/-- Extract one field from a tree of blocks, each with n fields. -/
def fields (bits n : ℕ) (get : ℕ → ℕ) (i : ℕ) :=
  Nat.land (Nat.shiftRight (get i) (Nat.mul bits (Nat.mod i n))) (Nat.sub (Nat.shiftLeft 1 bits) 1)

/-- Each tag stores three column indices. A displacement resolves
collisions between observations in the menu lookup. The proofs use
only the results of these lookups, checked by `Table.valid`. -/
def decode (rows a b : ℕ) (tag col interval salt lookup answer : ℕ → ℕ) : Table where
  rows := rows
  entry i j := col (Nat.land (Nat.shiftRight (tag i) (Nat.mul 11 j)) 2047)
  menu i := answer (lookup (Nat.mod (Nat.add i (salt (Nat.mod i a))) b))
  rangeOf := interval

end Shannon.TernaryCorner.Data
