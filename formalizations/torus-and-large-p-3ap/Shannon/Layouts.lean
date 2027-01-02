module

public import Shannon.Conclusions

@[expose] public section

/-!
# Constructing the intervals on a divided column

This file and the data readers merely produce candidates. All interval
inclusions and all prices are checked on the resulting lists of panels.
A change between two affine demands is handled by clipping the crossing
point to each end of the interval.
-/

namespace Shannon

namespace Face
def meet (x y : Face) : Face := Corners.zip min x y
def join (x y : Face) : Face := Corners.zip max x y
def clip (x l r : Face) : Face := (x.join l).meet r
def size (x : Face) := max x.upper (-x.lower)
def lift (x : Face) : Face := 1+(1/2:Exact) • x
end Face

namespace Exact

def floorPos (x : Exact) := Nat.div (Nat.sub x.p x.n) x.d

/-- Order of the product rule, chosen from the variation of the factors. -/
def order (n : ℕ) (a b : Exact) :=
  let k := (natural (n*n)*a*b).floorPos
  if Nat.ble k 3 then (if Nat.ble k 0 then 1 else 2)
  else if Nat.ble k 15 then (if Nat.ble k 8 then 3 else 4)
  else if Nat.ble k 35 then (if Nat.ble k 24 then 5 else 6)
  else if Nat.ble k 63 then (if Nat.ble k 48 then 7 else 8)
  else if Nat.ble k 99 then (if Nat.ble k 80 then 9 else 10)
  else if Nat.ble k 143 then 12 else if Nat.ble k 224 then 15
  else if Nat.ble k 399 then 20 else 30

end Exact

namespace Row

def supply (n : ℕ) (b c : Face) (t : Bool) (r : Route) (s : Test)
    (f g : Face → Face) : List Item :=
  if c.le b then [] else
    let W : Panel := ⟨⟨r,s,t⟩,b,c,f b,f c,g b,g c⟩
    let k := if r = .free ∨ s = .free then 1
      else Exact.order n (W.x'-W.x).size (W.y'-W.y).size
    [⟨W,k⟩]

namespace Canvas
open Face
variable (C : Canvas) (p : Params) (n : ℕ)

def empty (_ : Face) : Face := 0
def askL (z) := (C.Q p z).meet (C.M₀ z)
def askH (z) := (C.R p z).meet (C.M z)
def askP (z) := (C.pos p z).meet (C.M z)

def lowerPeak := C.τ+const (1+(1-4*p.E)/2)
def upperPeak := C.lowerPeak p + const (6*p.D)
def gap := lift (C.l₀+C.l₁)

def crossing :=
  C.l₀+(1/(C.m-1/2):Exact) • (C.Q p C.l₀-C.M₀ C.l₀)

def splitLow (l r : Face) (both : Bool) :=
  let v := (C.crossing p).clip l r
  supply n l v both .low .free (C.askL p) empty ++
  supply n v r both .low .free (C.askL p) empty

def splitHigh (l r : Face) (both fee : Bool) :=
  let a := C.gap
  let v := (a+(1/(2*C.m-1):Exact) • (C.M a-C.R p a)).clip l r
  let add x y := if fee then supply n x y both .high .plus (C.askH p) (C.pos p)
    else supply n x y both .high .free (C.askH p) empty
  add l v ++ add v r

def lowerBody (both : Bool) :=
  let a := C.l₀.join C.τ
  let b := C.u-C.l₁
  let t := if Exact.lt (21/20) C.h.lower then b else C.h₀.clip a b
  let z := C.h.meet (C.lowerPeak p)
  let y := if both then t.meet z else t
  let end₀ := if both then
      supply n y z true .low .free C.M₀ empty ++ supply n z C.h true .low .plus (C.askL p) (C.pos p)
    else
      supply n y b false .low .free C.M₀ empty ++ supply n b C.h false .low .free (C.Q p) empty
  supply n C.l₀ a both .low .minus (C.askL p) (C.neg p) ++ C.splitLow p n a y both ++ end₀

def lowerSecond :=
  let a := C.l₁.join C.τ
  let b := C.u-C.l₀
  let z := C.h.meet (C.lowerPeak p)
  supply n C.l₁ a false .low .minus C.M₁ (C.neg p) ++
  supply n a b false .low .free C.M₁ empty ++
  supply n b z false .free .free empty empty ++
  supply n z C.h false .free .plus empty (C.pos p)

def upperBody (both : Bool) :=
  let a := C.gap
  let u := lift C.u
  let z := u.meet (C.upperPeak p)
  let w := if a.le (C.lowerPeak p) then (C.lowerPeak p).clip a z else a
  supply n C.h a both .high .free (C.R p) empty ++
  C.splitHigh p n a w both false ++ C.splitHigh p n w z both true ++
  if both then C.splitHigh p n z u false false else []

def signedTracks (both : Bool) : Tracks :=
  if both then ⟨C,C.lowerBody p n true ++ C.upperBody p n true,[]⟩ else
  ⟨C,C.lowerBody p n false ++
       supply n C.h C.gap false .high .free (C.R p) empty ++
       C.splitHigh p n C.gap (lift C.u) false false,
    C.lowerSecond p n ++ C.upperBody p n false⟩

def splitTest (l r : Face) (high : Bool) :=
  let a := C.gap
  let v := (a+(1/(2*C.m-p.μ/2):Exact) • (C.M a-C.pos p a)).clip l r
  let add x y := if high then supply n x y false .high .plus (C.R p) (C.askP p)
    else supply n x y false .free .plus empty (C.askP p)
  add l v ++ add v r

def sharedTracks : Tracks :=
  let a := C.gap
  let u := lift C.u
  let b := C.h.meet u
  let w := C.lowerPeak p
  let l := C.u-C.l₀
  ⟨C,supply n C.l₀ C.u false .low .leg (C.Q p) C.M₀ ++
     supply n C.u a false .low .free (C.Q p) empty ++
     supply n a b false .low .plus (C.Q p) C.M ++
     supply n b u false .high .plus (C.R p) C.M,
    supply n 0 l false .free .leg empty C.M₁ ++
     supply n l w false .free .free empty empty ++
     supply n w a false .free .plus empty (C.pos p) ++
     C.splitTest p n a b false ++ C.splitTest p n b u true⟩

end Canvas
end Row
end Shannon
