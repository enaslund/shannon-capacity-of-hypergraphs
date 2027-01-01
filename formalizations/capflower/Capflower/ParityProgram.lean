module

public import Shannon.History
public import Capflower.ParitySeeds

@[expose] public section

/-!
# Checking a finite parity comparison

The arguments `r i k` mean to take record r steps back, add position i
and use support k. An instruction computes both parity classes.
The even class can also start from a triangle on three positions.
-/

namespace Shannon.Capflower.Masks
open Tensor Target Tangent Axial

inductive Instruction where
  | pair (i j : ℕ)
  | step (r i k s j l : ℕ)
  | triangle (r i k x y z p : ℕ)

variable (b : Book) (D : Table) (a : History Record)

def execute : Instruction → Record
  | .pair i j => start b D i j
  | .step r i k s j l => ⟨(step b D (a.get r) i k).x,(step b D (a.get s) j l).y⟩
  | .triangle r i k x y z p => ⟨(step b D (a.get r) i k).x,three b D x y z p⟩

variable {b D a} {M : Market}

lemma execute_ok (h : a.Safe (Safe b M D)) (u : Instruction) : Safe b M D (execute b D a u) := by
  cases u with
  | pair i j => exact start_ok b M D i j
  | step r i k s j l => exact ⟨((h.get r).step i k).1,((h.get s).step j l).2⟩
  | triangle r i k x y z p => exact ⟨((h.get r).step i k).1,three_ok b M D x y z p⟩

def price (b : Book) (D : Table) (l : List Instruction) :=
  let a := l.foldl (fun s u => s.push (execute b D s u)) (History.nil empty)
  close b D (a.get 0)

theorem valid (b : Book) (M : Market) (D : Table) (l : List Instruction) : M.Valid b (price b D l) 1 := by
  have h := (History.safe_nil (P := Safe b M D) Safe.empty).run (execute b D) execute_ok l
  exact (h.get 0).close

end Shannon.Capflower.Masks
