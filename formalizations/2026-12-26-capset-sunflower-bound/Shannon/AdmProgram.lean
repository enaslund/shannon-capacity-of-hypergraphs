module

public import Shannon.AdmBlocks

@[expose] public section

/-!
# Instructions for the signed certificate

A catalog stores the three kinds of quotient tree. The checks expand
the rectangles and test every reading, including coincident entries.
Each instruction is a natural number with 16-bit fields. The lowest
field packs the operation in four bits and the destination in twelve.
The arguments of `action` follow in order of increasing significance.
A signed or even-form reference 2j+1 exchanges the two symmetric arms
or the first two letters of row j.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit

structure Catalog where
  signed : Array Tree
  even : Array Tree
  merge : Array (ℕ × Tree)

def Book.first (s : Book) : Tr Term := ⟨one,zero,atVar s.hints 0⟩

def second (r : DirectionPair) (z : Tr Term) : Tr Term :=
  ⟨mul r.alpha z.a,mul r.alpha z.b,r.beta⟩

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family}

lemma Live.first (h : Live V s y f) : Edge V y s.first :=
  ⟨⟨_,_,_⟩,⟨one_ok,zero_ok,h.lam⟩,through_zero V⟩

lemma second_ok {r : DirectionPair} {z : Tr Term}
    (hr : Certified V y r) (hz : Supports V y z) : Edge V y (second r z) := by
  obtain ⟨_,_,_,_,_,_,ha,hb,_,h⟩ := hr
  obtain ⟨_,e,q⟩ := hz
  exact ⟨⟨_,_,_⟩,⟨mul_ok ha e.1,mul_ok ha e.2.1,hb⟩,
    through_one ha.1 h q e.1.1 e.2.1.1 e.2.2.1⟩

def signedCheck (u : Tree) :=
  u.check (rectangles 3 signedLabels) (together (Ak 2) (together (Ak 2) (Ak 2)))

def evenCheck (u : Tree) :=
  u.check (rectangles 4 signedLabels) (together evenRel (together (Ak 2) (Ak 2)))

def productRow (s : Book) (t : Table) (r : ℕ → ℕ) (u : Tree) : Entry :=
  if signedCheck u then
    .form (choose (signedGate (t.bank fun i => r (i+4))
      (signedSide (s.aux (r 1)) (s.aux (r 2))) u) (r 3))
  else empty

def evenRow (s : Book) (t : Table) (r : ℕ → ℕ) (u : Tree) : Entry :=
  if evenCheck u then
    .even (evenGate (t.bank fun i => r (i+3))
      (signedSide (s.aux (r 1)) (s.aux (r 2))) u)
  else empty

def face (v : Four Term) : Tr Term := ⟨v.a,v.c,v.d⟩

/-- Operations 0–5 give initial estimates and slopes, 6–7 transport estimates,
8–9 evaluate quotient trees and 10–15 build, split and close parity classes. -/
def action (s : Book) (c : Catalog) (t : Table) (r : ℕ → ℕ) : ℕ → Entry
  | 0 => .form axis
  | 1 => .form (s.offer (r 0)).2
  | 2 => .form (directionForm (s.select (r 0)))
  | 3 => .form (onEnd s.hints)
  | 4 => .edge s.first
  | 5 => .edge (second (s.select (r 0)) (t.sign (r 1)))
  | 6 => .form (choose (evolve (r 0 + r 7*65536 + r 8*65536^2) (r 1) (t.get (r 2)).slope
      (s.select (r 3)) (s.select (r 4)) (t.sign (r 5))) (r 6))
  | 7 => .form (choose (face (t.four (r 0))) (r 1))
  | 8 => productRow s t r (c.signed[r 0]?.getD (.leaf 64))
  | 9 => evenRow s t r (c.even[r 0]?.getD (.leaf 64))
  | 10 => start s (r 0) (r 1)
  | 11 => startPair s (t.sign (r 1)) (r 0)
  | 12 =>
    let p := c.merge[r 0]?.getD (0,.leaf 0)
    t.join (fun i => r (i+1)) p.1 p.2
  | 13 => t.close r
  | 14 => t.cut r false
  | 15 => t.cut r true
  | _ => empty

variable {w : World} {t : Table}

lemma Live.action (h : Live V s y f) (m : MatchWorld V s y w) (g : t.Safe V y w)
    (c : Catalog) (r : ℕ → ℕ) (j : ℕ) : Right V y w (action s c t r j) := by
  have a := h.box
  have b := signedFiber (h.aux (r 1)) (h.aux (r 2))
  match j with
  | 0 => exact axis_ok
  | 1 => exact (h.offer _).lower
  | 2 => exact (h.select _).form
  | 3 => exact h.endpoint
  | 4 => exact h.first
  | 5 => exact second_ok (h.select _) (g.sign _)
  | 6 => exact (evolve_ok a _ _ (g.get _).slope (h.select _) (h.select _) (g.sign _)).choose _
  | 7 => exact (g.four _).face.choose _
  | 8 =>
    rw [Partition.action,productRow]
    split
    next e => exact (b.signed a (g.bank _) e).choose _
    · exact empty_ok
  | 9 =>
    rw [Partition.action,evenRow]
    split
    next e => exact b.major a (g.bank _) e
    · exact empty_ok
  | 10 => exact m.start _ _
  | 11 => exact m.startPair a (g.sign _) _
  | 12 => exact g.join _ a _ _
  | 13 => exact g.close _ a m
  | 14 => exact g.cut _ a false
  | 15 => exact g.cut _ a true
  | _+16 => exact empty_ok

def field (z j : ℕ) := (z >>> (16*j)) % 65536

def write (s : Book) (c : Catalog) (t : Table) (z : ℕ) :=
  t.set ((z >>> 4) % 4096) (action s c t (fun i => field z (i+1)) (z % 16)) 12

def run (s : Book) (c : Catalog) := List.foldl (write s c)

lemma Live.run (h : Live V s y f) (m : MatchWorld V s y w) (c : Catalog) (l : List ℕ)
    (g : t.Safe V y w) : (run s c t l).Safe V y w := by
  induction l generalizing t with
  | nil => exact g
  | cons z l ih => exact ih (g.set (h.action m g c _ _) _ _)

end Shannon.Adm.Partition
