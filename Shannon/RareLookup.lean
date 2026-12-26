module

public import Shannon.ActiveRows

@[expose] public section
set_option maxHeartbeats 4000000

/-!
# Six binary coordinates for the exceptional dimension

The first two coordinates are θ and φ, the next three form ψ and the
last one is c. A path records a terminal class of the quotient. The six
bits stored with the path supply point labels of length six, five, or
three, after the indicated coordinates have been read.
-/

namespace Shannon.Layer.Active.Rare
open Flags
abbrev Bit := Vector 6
abbrev Path := Fin 14
abbrev Tile := Path × Bit

def five (p : Bit) : Vector 5 := ![p 0,p 1,p 2,p 3,p 4]
def psi (p : Bit) : Vector 3 := ![p 2,p 3,p 4]

def I : Path := 0
def C : Path := 1
def D (s : Bool) : Path := if s then 8 else 2
def Q (s : Bool) : Path := if s then 9 else 3
def B₀ (s : Bool) : Path := if s then 10 else 4
def R (s : Bool) : Path := if s then 11 else 5
def B₁ (s : Bool) : Path := if s then 12 else 6
def T (s : Bool) : Path := if s then 13 else 7

def both (path : Bool → Path) (p : Bit) : List Tile :=
  [(path false,p),(path true,p)]

def special (p : Bit) : Bool := decide (five p = 0 ∧ p 5 = 1)

/-- The list of all possible readings of one physical flag. -/
def read (i j : Bit) : List Tile :=
  if i=0 then [(I,j)]
  else if five i=0 then
    if five j=0 then [] else both Q ![j 0,j 1,j 2,j 3,j 4,0]
  else if i 0=1 then
    let h := if j 0=1 then i+j else j
    let s := decide ((i+h) 1=1)
    if five h=0 then [] else if h 1=1 then [(R s,0)] else [(D s,h)]
  else if j 0=1 then
    if i 1=0 then [(C,0)]
    else if i 5=0 ∧ j 5=1 then both B₁ 0 else both B₀ 0
  else if i 1=1 ∧ i 5=0 ∧ (special j || special (i+j)) then both T 0
  else []

def use (i j : Bit) : Bool :=
  decide (i 0=1 ∨ j 0=1 ∨ five i=0 ∨ five j=0 ∨ five i=five j)

def span (i j : Bit) : List Bit := [0,i,j,i+j]

lemma swap_extension : ∀ i j : Bit, read i (i+j) = read i j := by decide +kernel

lemma include_read : ∀ i j : Bit, ∀ t ∈ read i j, use i j = true := by
  have h : ∀ i j : Bit, (read i j).all (fun _ => use i j) = true := by decide +kernel
  simpa only [List.all_eq_true] using h

lemma use_span : ∀ i j : Bit, use i j = true →
    ∀ x ∈ span i j, ∀ y ∈ span i j, use x y = true := by
  have h : ∀ i j : Bit, use i j = true →
      (span i j).all (fun x => (span i j).all (fun y => use x y)) = true := by decide +kernel
  simpa only [List.all_eq_true] using h


def side (p : Path) : Fin 3 := if p=C then 0 else if p.val ≥ 8 then 2 else 1
def component (p : Path) : Fin 3 :=
  if p=T false ∨ p=T true then 2
  else if p=Q false ∨ p=Q true ∨ p=B₀ false ∨ p=B₀ true then 0 else 1

def same (a b c : Path) : Bool := decide (a=b ∧ b=c)

def signedCase (a b c : Path) : Bool :=
  let i := side a
  let j := side b
  let k := side c
  decide (a≠I ∧ b≠I ∧ c≠I ∧ ¬(i=j ∧ j=k) ∧
    ((i≠0 ∧ j≠0 ∧ k≠0) ∨ (i=0 ∧ j=k) ∨ (j=0 ∧ i=k) ∨ (k=0 ∧ i=j)))

def ternaryCase (a b c : Path) : Bool :=
  let i := component a
  let j := component b
  let k := component c
  decide (a≠I ∧ b≠I ∧ c≠I ∧ a≠D false ∧ b≠D false ∧ c≠D false ∧
    a≠D true ∧ b≠D true ∧ c≠D true ∧ side a=side b ∧ side b=side c ∧
    i≠j ∧ j≠k ∧ k≠i)

def compatible (a b c : Path) : Bool := same a b c || signedCase a b c || ternaryCase a b c

def proper (x y z : Tile) : Bool :=
  if same x.1 y.1 z.1 then
    if x.1=I then decide (x.2+y.2+z.2=0)
    else if x.1=D false ∨ x.1=D true then decide (psi x.2+psi y.2+psi z.2=0)
    else if x.1=Q false ∨ x.1=Q true then decide (five x.2+five y.2+five z.2=0)
    else false
  else compatible x.1 y.1 z.1


lemma compatible_swap : ∀ a b c, compatible a c b = true → compatible a b c = true := by
  decide +kernel

lemma diagonal : ∀ i j : Bit, ∀ x ∈ read i j, ∀ y ∈ read i j, ∀ z ∈ read i j,
    compatible x.1 y.1 z.1 = true := by
  have h : ∀ i j : Bit, (read i j).all (fun x => (read i j).all (fun y =>
      (read i j).all (fun z => compatible x.1 y.1 z.1))) = true := by decide +kernel
  simpa only [List.all_eq_true] using h

lemma unique : ∀ i j : Bit, ∀ x ∈ read i j, ∀ y ∈ read i j, x.1=y.1 → x=y := by
  have h : ∀ i j : Bit, (read i j).all (fun x => (read i j).all (fun y =>
      decide (x.1=y.1 → x=y))) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

def accepted (a b c : List Tile) : Bool :=
  a.all fun x => b.all fun y => c.all fun z => proper x y z

end Shannon.Layer.Active.Rare
