module

public import Shannon.AdmControls
public import Shannon.AdmMixed
public import Shannon.AdmEvolutionDef

@[expose] public section

/-!
# The full signed program

Form references use the parity convention of the cube program. In a
product instruction the auxiliary indices select normalized inputs and
the output bit exchanges the arms. Cube instructions supply two auxiliary
indices. A square exchanges the two positive coordinates of the auxiliary
and of the inner form to match the order in the signed-square theorem.

The directional instruction first selects a lower form and a normalized
direction. The two may come from different contacts. Every evolution,
including the axial case, uses a rational time on the same grid.
-/
namespace Shannon.Adm.Full

open AdmCircuit Program Shannon.Adm.Cube AdmEvolution

def readForm (b : Bank) (j : ℕ) := choose (fetch b (j/2)) j

def changeForm (x : Hint) (tick i j : ℕ) (t : Tr Term) : Tr Term :=
  let r := select x i
  let c := select x j
  evolve tick (atVar x 0) c.left c.right r.alpha r.beta t

def action (x : Hint) (b : Bank) : List ℕ → Tr Term
  | [0] => basic x
  | [1] => axis
  | [2] => onEnd x
  | [3,j,flip] =>
    let r := ref j
    if r.ordinary then choose (form x r) flip else axis
  | [7,i] => directionForm (select x i)
  | [8,tick,i,j,key,flip] => choose (changeForm x tick i j (readForm b key)) flip
  | [6,k,flip,m,s,p] => choose (squareRow (readForm b p)
      (readForm b m).swap (readForm b s) (auxiliary x k).swap) flip
  | tag::pos::k::l::flip::refs =>
    let t := if tag = 4 then nc else a83
    let L := fun j : ℕ => readForm b (refs[j]?.getD 0)
    choose (t.mixed pos (auxiliary x k) (auxiliary x l) L) flip
  | _ => axis

def bank (x : Hint) (b : Bank) : List (List ℕ) → Bank
  | [] => b
  | r::rs => bank x (b.push (action x b r)) rs

def test (x : Hint) (b : Bank) : List ℕ → Vec
  | [9,i,j,w] =>
    let r := select x i
    let c := select x j
    bill (add (prod r.alpha c.left) (prod r.beta c.right)) w
  | [i,j,w] =>
    let t := fetch b i
    let idx := if j = 0 then 0 else 2*(j-3)+1
    bill (if j=1 then t.a else if j=2 then add t.b t.c
      else dot t (auxiliary x idx)) w
  | _ => []

def block : List (List ℕ) → Vec
  | x::[m]::rest => collect (test x (bank x #[] (rest.take m))) (rest.drop m)
  | _ => []

def transcript (s : List (List (List ℕ))) : Vec := collect block s

end Shannon.Adm.Full
