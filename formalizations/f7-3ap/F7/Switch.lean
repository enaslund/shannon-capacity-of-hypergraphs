module

public import F7.Orders

/-!
# Decoding the three orders

A single match uses a reserved copy, one column and a pending tail.
A pair uses a reserved copy and two columns. A triple uses three
columns. The latter two also use an auxiliary point in one of two
tables. The same triple order works for both bases of the last column.
-/

@[expose] public section
namespace Shannon.Seven

def Slot.edges (s : Slot) :=
  (choices s.ids s.ids s.ids).filter fun t => s.rel t.1 t.2.1 t.2.2

lemma edge {s : Slot} {i j k : ℕ} {x y z : Word}
    (hx : reads s i x) (hy : reads s j y) (hz : reads s k z) (h : ap x y z) :
    (j,i,k) ∈ s.edges :=
  List.mem_filter.mpr ⟨mem_choices.mpr ⟨hy.1,hx.1,hz.1⟩,
    Slot.obstruction hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 h⟩

namespace Game
open Slot

def layout (g : Game) (b : Bool) : Layout :=
  match g with
  | single => (front, col true, idle)
  | pair => (front, col true, col false)
  | triple => (col true, col true, col b)

def aux (g : Game) (r : ℕ) : ℕ :=
  if g = single then g.code r / 100 else g.code r / 10 % 100

def plan (g : Game) (r : ℕ) : Plan :=
  let w := g.code r
  let a := w / 100000
  let b := w / 10000 % 10
  let c := w / 1000 % 10
  let d := w / 10 % 10
  let e := w % 10
  match g with
  | single =>
    let t := decide (28 ≤ w / 100)
    ⟨(e,d,0), (t && e == 0, t && d == 4, false), w / 100 != 29⟩
  | pair => ⟨(c,a,b), (e.testBit 2, e.testBit 0, e.testBit 1), true⟩
  | triple => ⟨(a,b,c), (e.testBit 0, e.testBit 1, e.testBit 2), true⟩

def shape (g : Game) (p : Key) : Bool :=
  match g with
  | single => false
  | pair => ((p.1 == 1) ^^ (p.2.1 == 0)) ^^ (p.2.2 == 0)
  | triple => p.1 == 0 || p.2.1 == 0 || p.2.2 == 0

def kind (g : Game) (r : ℕ) := g.shape (g.plan r).labels

def good (g : Game) (r : ℕ) : Bool :=
  let p := g.plan r
  let s := g.layout false
  let j := g.aux r
  p.valid s &&
    (if g = single then decide (j ∈ tailIds) else decide (j < 16)) &&
    (p.expands s).all fun a =>
      (g.shape a == g.kind r) && ((g.ranks a).atId j == r+1) &&
      ((g.ranks a).flagsAt j == p.mask s)

/-- The cases here keep the auxiliary triples shared while checking
all the combinations of labels. -/
def tableTest : Bool → Bool → Bool → Ranks → Ranks → Ranks → Three Bool → Bool
  | false, false, false => Ranks.test (Table.triples false false false) 16
  | false, false, true  => Ranks.test (Table.triples false false true) 16
  | false, true,  false => Ranks.test (Table.triples false true false) 16
  | false, true,  true  => Ranks.test (Table.triples false true true) 16
  | true,  false, false => Ranks.test (Table.triples true false false) 16
  | true,  false, true  => Ranks.test (Table.triples true false true) 16
  | true,  true,  false => Ranks.test (Table.triples true true false) 16
  | true,  true,  true  => Ranks.test (Table.triples true true true) 16

lemma tableTest_eq (a b c : Bool) :
    tableTest a b c = Ranks.test (Table.triples a b c) 16 := by
  cases a <;> cases b <;> cases c <;> rfl

def test (g : Game) (a b c : Key) : Bool :=
  let check := if g = single then Ranks.test tailTriples 30
    else tableTest (g.shape a) (g.shape b) (g.shape c)
  check (g.ranks a) (g.ranks b) (g.ranks c) (hits (g.layout false) a c)

def verified (g : Game) (s : Layout) : Bool :=
  s.1.edges.all fun (u,i,r) => s.2.1.edges.all fun (v,j,t) => s.2.2.edges.all fun (w,k,z) =>
    g.test (i,j,k) (u,v,w) (r,t,z)

end Game
end Shannon.Seven
