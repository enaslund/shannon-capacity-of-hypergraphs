module

public import Shannon.Layouts

@[expose] public section

/-! # Reading the controls for the divided interval

A natural number records a right edge, the branch of the lower
envelope, a choice of layout, the slope, and two to four corner
arrays. All prices are in units of 10⁻⁷. A right edge is given in
billionths or by reference to an exact intersection.
-/

namespace Shannon.Row
namespace Control

variable (p : Params) (R : Ramp)

def endpoint (j : ℕ) (a φ c width fee ν w : Exact) :=
  if Nat.ble j 999999999 then Exact.billionths j
  else if j == 1000000000 then 0
  else if j == 1000000001 then width
  else if j == 1000000002 then fee
  else if j == 1000000003 then 2*ν
  else if j == 1000000004 then 2*w-3
  else if j == 1000000005 then (c-φ)/(p.K-R.m)
  else if j == 1000000006 then (p.L a-φ)/p.slope
  else (p.L a-c)/(R.m-p.B-p.g)

def get (z i mask : ℕ) := Nat.land (Nat.shiftRight z i) mask

def right (z : ℕ) : Edge :=
  let fee := R.border p-R.lo
  ⟨endpoint p R (get z 0 1073741823) R.a.l R.φ.l R.c.l R.W.l fee.l R.ν.l R.J.l,
   endpoint p R (get z 30 1073741823) R.a.r R.φ.r R.c.r R.W.r fee.r R.ν.r R.J.r⟩

def heights (l r : Edge) (z : ℕ) : Face × Face :=
  let G := R.levels p l r
  let i := get z 60 3
  let h := if i == 0 then G.slope else if i == 1 then G.roof else G.base
  let top := (G.slope.join G.roof).join G.base
  if r.le ((2:Exact) • R.ν) then (h,top+Face.const (3/10))
  else if r.le ((2:Exact) • R.J-3) then (h,top)
  else (if G.slope.le h then h else G.slope,G.slope)

def price (z i : ℕ) := Exact.rat (get z i 16777215) 10000000
def corners (z i : ℕ) : Face :=
  ⟨price z i,price z (i+24),price z (i+48),price z (i+72)⟩

def chart (l r : Edge) (z : ℕ) : Canvas :=
  let mode := get z 62 3
  let m := Exact.rat (get z 64 4294967295) 10000000
  let (h,y) := heights p R l r z
  let j := Canvas.twiceF h
  let pair := mode == 0
  let joint := mode == 3
  let d := -corners z 96
  let f := if joint then d else -corners z 192
  let b₀ := -((corners z (if joint then 192 else 288)).meet (Face.const (3*p.D)))
  let b : Face := if pair then 0 else if joint then b₀.join (h-1) else b₀
  let t := (0:Face).join (-b)
  let cap := Face.const (1-4*p.E+12*p.D)
  let u := if j.le cap && y.le h then cap else j.meet cap
  let a := if pair then u-corners z 288 else if joint then b else b.join (j-b)
  let width := if pair then corners z 288 else if mode == 2 then (h-a).meet (corners z 384)
    else h-a
  let x := (R.lo+l).tile (R.lo+r)
  let last := (R.after p l).tile (R.after p r)
  ⟨pair,m,t,a+t,b+t,width+(a+t)+(b+t),d-m • (a+t),f-m • (b+t),
    h+t,(if pair then y.join h else y)+t,x,last⟩

def cell (n : ℕ) (l : Edge) (z : ℕ) : Cell :=
  let r := right p R z
  let C := chart p R l r z
  let T := if C.shared then C.sharedTracks p n else C.signedTracks p n (get z 62 3 == 3)
  ⟨l,r,T⟩

def cells (n : ℕ) : Edge → List ℕ → List Cell
  | _, [] => []
  | l, z::zs => cell p R n l z :: cells n (right p R z) zs

end Control
end Shannon.Row
