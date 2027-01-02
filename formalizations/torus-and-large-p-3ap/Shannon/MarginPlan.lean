module

public import Shannon.Controls

@[expose] public section

/-! # Constructing the two lists of undivided intervals -/

namespace Shannon.Row
namespace Ramp
open Edge
variable (R : Ramp) (p : Params)

def crossing := (1/(p.K-R.m)) • (R.c-R.φ)
def kink (l r : Edge) := if Exact.lt R.m p.K then min r (max l (R.crossing p)) else r
def shortWidth (w : Edge) := min (p.length (R.a+w)) (min (R.env p w) (R.line w))

def early (l r : Edge) : List Part :=
  if r.le l then [] else
  [⟨⟨R.a+l,R.a+r,true,(R.shortWidth p l).tile (R.shortWidth p r)⟩,1⟩]

def fullPart (n : ℕ) (upper : Bool) (l r : Edge) : List Part :=
  if r.le l then [] else
  let a := if upper then reflect r else l
  let b := if upper then reflect l else r
  let y := p.μ*(r-l).top
  [⟨⟨a,b,false,0⟩,Exact.order n (b-a).top y⟩]

def lowPlan (n : ℕ) :=
  let r := const R.θ-R.a
  let k := R.kink p 0 r
  let a := min k (max 0 ((1/p.slope) • (p.length R.a-R.φ)))
  let b := min r (max k ((1/(R.m-p.B-p.g)) • (p.length R.a-R.c)))
  let u := min R.lo (R.border p)
  R.early p 0 a ++ R.early p a k ++ R.early p k b ++ R.early p b r ++
    fullPart p n false (const R.θ) u ++ fullPart p n false u R.lo

def late (l r : Edge) : List Part :=
  if r.le l then [] else
  let u := l-R.high
  let v := r-R.high
  let d := R.line (u+v) + R.c - R.env p (u+v) - R.φ
  let w := if Exact.le 0 (d.l+d.r) then R.env p else R.line
  let t x := const p.C-(2:Exact) • w x
  [⟨⟨reflect r,reflect l,true,(t v).tile (t u)⟩,1⟩]

def subdivide (n : ℕ) (l r : Edge) :=
  let k := (Exact.natural (2*n)*(r-l).top).floorPos+1
  let atIndex i := l+(Exact.fraction i k) • (r-l)
  (List.range k).reverse.flatMap fun i => R.late p (atIndex i) (atIndex (i+1))

def highPlan (n m : ℕ) : List Part :=
  let l := R.hi
  let r := R.endp
  let z := min r R.bend
  let w := min r (max l (R.border p))
  let v := if z.le w then w else min z w
  let u := max v z
  let k := R.high+R.kink p (z-R.high) (u-R.high)
  R.subdivide p m u r ++ R.late p k u ++ R.late p z k ++
    fullPart p n true v u ++ fullPart p n true l (min z v)

def margins (n m : ℕ) : Margin :=
  ⟨R.lowPlan p n,R.highPlan p n m⟩

def plans (k n m : ℕ) : Margins :=
  fun i => (R.restrict (Edge.subinterval k i)).margins p n m

end Ramp
end Shannon.Row
