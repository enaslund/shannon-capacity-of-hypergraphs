module

public import Shannon.AdmCompatibility
public import Shannon.AdmValOps

@[expose] public section

/-!
# Ordered refinements of the four-letter alphabet

Each auxiliary binary contact is normalized. A leaf may retain one or
both of the last two factors in full, at unit price. This permits two
independent orders within a single comparison.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

namespace Expansion

/-- In a digit, 0 is singleton, 1 is doubled and 2 retains both. -/
def choices (n : ℕ) : List (Fin 2) :=
  if n = 0 then [1] else if n = 1 then [0] else [0,1]

abbrev Cell := Fin 4 × Fin 2 × Fin 2 × Fin 2

def labels (i : ℕ) : List Cell :=
  List.product [Fin.ofNat 4 (i/1000)] (List.product [Fin.ofNat 2 (i/100+1)]
    (List.product (choices (i/10%10)) (choices (i%10))))

abbrev rel : Weak Cell := together evenRel (together S2 (together S2 S2))
local instance (i j k : Fin 2) : Decidable (S2 i j k) := by unfold S2; infer_instance

open Adm.Partition.Tree
def sun := pair true 0
def plus := pair false 0

def dual : Tree :=
  let z₃ := sun (plus (leaf 1121) (leaf 2022)) (plus (leaf 112) (leaf 1021))
  let z₂ := sun z₃ (plus (leaf 1120) (leaf 12))
  let z₁ := sun z₂ (plus (leaf 102) (leaf 1020))
  let z₀ := sun z₁ (leaf 2)
  sun (leaf 3122) z₀

set_option maxHeartbeats 5000000 in
theorem valid : dual.check labels rel = true := by
  apply Tree.checked
  decide +kernel

end Expansion
end Shannon.AdmVal
