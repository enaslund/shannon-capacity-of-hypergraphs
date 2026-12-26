module

public import Shannon.CapFullLift

@[expose] public section

/-!
# Instructions for the full capset certificate

Each comparison uses the same five local slots. The indices below give
their global names. A side payment for each scalar uses the adverse
endpoint of its interval. Any remaining discrepancy is bounded by the
absolute coefficient sum in the final check.
-/
namespace Shannon.CapFull
open Ledger CapPrice

/-- Numerators of the two endpoints, followed by the common denominator. -/
def box : ℕ → ℕ × ℕ × ℕ
  | 0 => (192,200,1)
  | 1 => (160,168,1)
  | 2 => (192,368,1)
  | 3 => (160,160,1)
  | 4 => (192,360,1)
  | 5 => (16,17,16)
  | 6 => (24,25,24)
  | 7 => (96,98,1)
  | 8 => (96,104,1)
  | 9 | 10 => (1,100,100)
  | 11 => (24,36,1)
  | 12 => (24,48,1)
  | 13 => (108,228,1)
  | i => if i < 26 then (1,10^5,1) else (1,10^8,1)

def endpoint (i : ℕ) (low : Bool) : Expr :=
  let (a,b,d) := box i
  if low then CapPrice.residual (constQ (lg a d)) 2
  else add (unit 2) (constQ (lg d b))

def slope : Expr :=
  let p := frac 926293859649
  let a := add (unit 2) (qlog (p/2.7182818286))
  let b := add (add (unit 1) (unit (2*926293859649+10))) (qlog (1/3))
  CapPrice.residual (add a (scale p⁻¹ b)) 3

def tailRow : Expr :=
  CapPrice.residual
    (join 0.999998457122 (add (qlog tailA) (unit 2)) (qlog tailB)) 3

def projected (t : ProductInput) : Expr :=
  let y := localProduct t (unit 2)
  CapPrice.residual (join 0.997773508 (add (qlog (1-1/128)) y) (qlog (12/128))) 3

def expression (t : Term) := CapPrice.residual t.run 5

def lift (l : Ledger.Line) : CapLedger.Line :=
  let r := fun j => l.arg (j+2)
  match l.arg 1 with
  | 31 => ⟨10,0,0,11,0,expression (Lift.height r)⟩
  | 32 => ⟨10,0,0,14,0,expression (Lift.select r)⟩
  | 33 => ⟨10,12,15,16,0,expression (Lift.armT r)⟩
  | 34 => ⟨10,17,13,18,0,expression (Lift.armW r)⟩
  | 35 => ⟨10,17,0,20,0,expression (Lift.armB r)⟩
  | 36 => ⟨10,19,21,22,0,expression (Lift.armC r)⟩
  | 37 => ⟨10,23,0,24,0,expression (Lift.armD r)⟩
  | 38 => ⟨10,25,0,26,0,expression (Lift.higher r 6)⟩
  | 39 => ⟨10,27,0,28,0,expression (Lift.higher r 7)⟩
  | 40 => ⟨10,29,0,30,0,expression (Lift.higher r 8)⟩
  | 41 => ⟨10,31,0,32,0,expression (Lift.higher r 9)⟩
  | _ => ⟨0,0,0,0,0,[]⟩

def schedules (l : Ledger.Line) : CapLedger.Line :=
  let t := readProduct l.left
  match l.arg 1 with
  | 11 => ⟨11,12,0,0,0,projected t⟩
  | 12 => ⟨12,13,0,0,0,signedRow 9 2 t⟩
  | 13 => ⟨14,15,0,0,0,signedRow 1 1 t⟩
  | 14 => ⟨16,17,0,0,0,signedRow 1 1 t⟩
  | 15 => ⟨18,19,0,0,0,signedRow 1 1 t⟩
  | 16 => ⟨20,21,0,0,0,signedRow 1 1 t⟩
  | 17 => ⟨22,23,0,0,0,signedRow 1 1 t⟩
  | 18 => ⟨24,25,0,0,0,signedRow 1 1 t⟩
  | 19 => ⟨26,27,0,0,0,signedRow 1 1 t⟩
  | 20 => ⟨28,29,0,0,0,signedRow 1 1 t⟩
  | 21 => ⟨30,31,0,0,0,signedRow 1 1 t⟩
  | 22 => ⟨32,33,0,0,0,signedRow 1 1 t⟩
  | _ => lift l

def entry (l : Ledger.Line) : CapLedger.Line :=
  match l.arg 1 with
  | 0 => ⟨0,1,2,2,4,CapTree.tree (readProduct l.left)⟩
  | 1 => ⟨0,3,4,2,4,CapTree.tree (readProduct l.left)⟩
  | 2 => ⟨0,0,0,0,0,target (l.arg 2)⟩
  | 3 => ⟨0,1,2,0,0,binary (l.arg 2)⟩
  | 4 => ⟨0,3,4,0,0,binary (l.arg 2)⟩
  | 5 => ⟨5,0,0,0,0,mix 64 1 128 1 (l.arg 2)⟩
  | 6 => ⟨8,1,0,0,0,mix 64 1 1 1 (l.arg 2)⟩
  | 7 => ⟨6,7,0,0,0,mix 48 1 48 1 (l.arg 2)⟩
  | 8 => ⟨5,6,7,8,9,CapShell.shell (l.arg 2) (l.arg 3) (l.arg 4) (l.arg 5) (l.arg 6)⟩
  | 9 => ⟨9,10,0,0,0,slope⟩
  | 10 => ⟨33,9,0,0,0,tailRow⟩
  | 50 => ⟨l.arg 2,0,0,0,0,endpoint (l.arg 2) true⟩
  | 51 => ⟨l.arg 2,0,0,0,0,endpoint (l.arg 2) false⟩
  | _ => schedules l

def paid (s : Ledger.Row) :=
  let l := Ledger.line s
  (entry l).scale ((l.arg 0:ℚ) / 10^31)

def decode (s : List Ledger.Row) :=
  (s.map fun l => Task.spawn fun _ => paid l).map Task.get

theorem decode_eq (s : List Ledger.Row) :
    decode s = s.map paid := by
  simp only [decode, List.map_map]
  rfl

end Shannon.CapFull
