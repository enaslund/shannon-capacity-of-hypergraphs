module

public import Mathlib.Data.Nat.Basic

@[expose] public section

/-! # Integer arithmetic for one averaged interval product -/

namespace Shannon.Probe.Bin

def N : ℕ := 256
def D : ℕ := 10000000

/-- One interval read. The real parameters and prices have denominator D.
The expanded endpoint test is used from grid index k onwards. -/
structure Row where
  col : ℕ
  d : ℕ
  b : ℕ
  a : ℕ
  k : ℕ
  lo : ℕ
  hi : ℕ
  u : ℕ

def Row.e (p : Row) := (p.lo+p.hi)/2
def Row.ext (p : Row) := 3*p.e/5

/-- Values at the knots. Field zero holds the constant, and the five
other fields record the change in each of the five prices. -/
structure Acc where
  den : ℕ
  value : ℕ → ℕ → ℕ

def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.add (acc f i) (Nat.add (f i) (f (i+1)))

/-- Clipped primitive of the linear interpolant, multiplied by 2a². -/
def prim (f : ℕ → ℕ) (a n v : ℕ) :=
  let x := min (a*n) v
  let i := x/a
  let r := x%a
  a*a*acc f i + (r*(2*a-r)*f i + r*r*f (i+1))

def Row.t (p : Row) (m : Bool) (i s : ℕ) :=
  if m then ((p.a+D)*N+p.b*i)-((p.d+p.b)*N+s*N)
  else p.d*N+p.b*i-s*N

def Row.ordinary (p : Row) (mid : Bool) (i : ℕ) (f : ℕ → ℕ) :=
  let g := fun s => f (p.t mid i s)
  if mid then 4*g 0 - (g p.lo+g (D-p.lo)+g p.hi+g (D-p.hi))
  else 2*(g 0-g D)+(if p.k ≤ i then 2*(g (2*D-p.ext)-g (2*D)) else 0)

def size (mid : Bool) := if mid then N else 2*N

def Row.cash (p : Row) (mid : Bool) (i : ℕ) :=
  let extra := if mid then 0 else if p.k ≤ i then p.e*N*2 else 0
  let win := p.ordinary mid i (fun s => s-p.a*size mid)
  let fee := win - (if mid then 0 else if p.k ≤ i then (2*p.e+p.ext)*N*2 else 0)
  (extra,fee)

def Row.base (p : Row) (mid : Bool) (L : Acc) (j i : ℕ) :=
  let x := p.ordinary mid i (prim (L.value j) p.a (size mid))
  let y := p.cash mid i
  x + (2*p.a)*L.den * ((if j ≤ 1 then y.2*D else 0) + if j == 0 then y.1*21250000 else 0)

/-- Normalize a knot index before recursing to the previous row. -/
def force (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => f (i+1)

def Row.next (p : Row) (mid : Bool) (L : Acc) : Acc where
  den := L.den*(4*p.a*N*p.u)
  value j := force fun i => p.base mid L j i + if p.col == j then p.base mid L 0 i else 0

def eval (mid : Bool) : List Row → Acc
  | [] => ⟨1,fun _ _ => 0⟩
  | r::l => r.next mid (eval mid l)

end Shannon.Probe.Bin
