module

public import Shannon.EdgeTree

@[expose] public section

/-!
# Transcript for the signed-edge lower bound

The first line specifies frequencies at scale 10^10. Every other line
has a payment and a test number. Tests 0, 1 and 2 give the contact
indices and summand shares for a comparison, cap inequality and square.
Test 3 lists the number of positions, their contacts, and two successive
arrays of pivots and shares in heap order. A failed shape test earns
nothing. The contradiction requires all credited tests to be valid.
-/

namespace Shannon.Edge

open AdmCircuit

def contact (g : Grid) (i j s t : ℕ) :=
  totalTwo s t (prod (sx g i) (xt j)) (prod (sy g i) (yt j))

def capTest (g : Grid) (i s t : ℕ) :=
  prod (Adm.frac 100000 224222)
    (totalTwo s t (prod (sx g i) (Adm.frac 2 1)) (prod (sy g i) (Adm.frac 1 1)))

def square (g : Grid) (l k i j s t u : ℕ) :=
  add
    (reset ((s+t)*D) (prod (sx g l)
      (totalTwo s t (prod (sx g k) (xt i)) (prod (sy g k) (prod (yt i) (xt j))))))
    (reset (u*D) (prod (sy g l) (prod (yt i) (yt j))))

def get (ls : List ℕ) (i : ℕ) := ls[i]?.getD 0

def adaptive (g : Grid) (w k : ℕ) (ls : List ℕ) :=
  match tree g (get ls) (get (ls.drop k)) (get (ls.drop (k+2^k-1)))
      k (Finset.range k) 0 with
  | some t => bill (prod (Adm.frac 100000 87127) t.2) w
  | none => []

def test (g : Grid) : List ℕ → Vec
  | [w,0,i,j,s,t] => bill (contact g i j s t) w
  | [w,1,i,s,t] => bill (capTest g i s t) w
  | [w,2,l,k,i,j,s,t,u] => bill (square g l k i j s t u) w
  | w::3::k::ls => adaptive g w k ls
  | _ => []

def parse (s : String) :=
  (s.splitOn "\n").map fun row =>
    (row.splitOn " ").map fun x => x.toNat?.getD 0

def collect (g : Grid) : List (List ℕ) → Vec
  | [] => []
  | row::rows => plus (test g row) (collect g rows)

def floors (g : Grid) := List.ofFn fun i : Fin 478 =>
  (if i.val%2 = 0 then freq g (i.val/2) else comp g (i.val/2),base)

/-- A block of tests and its proposed vector of coefficients. -/
abbrev Block := List (List ℕ) × Vec

def correct (g : Grid) (b : Block) := decide (collect g b.1 = b.2)

def payout : List Block → Vec
  | [] => []
  | b :: bs => plus b.2 (payout bs)

end Shannon.Edge
