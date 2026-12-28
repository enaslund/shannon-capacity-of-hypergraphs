module

public import Shannon.AdmValOps
public import Shannon.AdmValCarry

@[expose] public section

/-!
# The local rules of the signed product program

On ordinary pairs, leaf `5*i+j` uses classes `i,j` on the two inputs.
Class 0 consists of the all-zero word, 1 and 2 are the other words of
even and odd parity respectively.
For a carry, leaf `3*i+j` uses shell letter `i` and signed letter `j`.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

/-- Gate indices refer to the arguments of the current instruction. -/
inductive Rule where
  | join (i : ℕ) (t : Tree) (ok : classCheck i t = true)
  | carry (i : ℕ) (t : Tree) (ok : carryCheck i t = true)

open Shannon.Adm.Partition.Tree in
def rule : ℕ → Rule
  | 8 => .join 2 (.tri 0 (.pair false 0 (leaf 2) (leaf 10)) (leaf 7) (leaf 11)) (by decide +kernel)
  | 20 => .join 1 (.quad 0 (leaf 5) (leaf 1) (leaf 6) (leaf 12)) (by decide +kernel)
  | 25 => .carry 2 (.tri 0 (.pair false 0 (leaf 2) (leaf 6)) (leaf 7)
      (.pair true 1 (leaf 4) (.pair false 0 (leaf 3) (leaf 11)))) (by decide +kernel)
  | 26 => .carry 1 (.quad 0 (leaf 1) (leaf 9) (leaf 10)
      (.pair true 1 (leaf 5) (leaf 8))) (by decide +kernel)
  | _ => .join 0 (leaf 0) (by decide +kernel)

variable {Ω : Graph} {V : Global Ω} {α : Type} {F : Ops α} {L : α → ℝ → Prop}

def Ops.use (F : Ops α) (r : ℕ → ℕ) : Ops α :=
  { F with
    sun := fun j => F.sun (r j)
    tri := fun j => F.tri (r j)
    quad := fun j => F.quad (r j) }

lemma Sound.use (h : Sound V F L) (r : ℕ → ℕ) : Sound V (F.use r) L :=
  { h with
    sun := fun j => h.sun (r j)
    tri := fun j => h.tri (r j)
    quad := fun j => h.quad (r j) }

end Shannon.AdmVal
