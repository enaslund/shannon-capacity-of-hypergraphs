module

public import Shannon.AdmRules
public import Shannon.AdmJointArithmetic
public import Shannon.OneMarkRate
public import Shannon.AdmIssue
public import Shannon.AdmPivot
public import Shannon.AdmOrderedMark
public import Shannon.AdmPulsePrice

@[expose] public section

/-!
# Instructions for the signed certificate

The first five bits encode an operation, the next ten its
destination. The arguments of `action` normally occupy 16-bit fields
starting at bit twenty.

Instruction 12 joins two groups of five registers. It uses bits
15–19 for the merge rule and 11-bit fields for the remaining arguments.
For the class of the all-zero word we need only the first register
in each group, so we store just two addresses.

A signed or even-form reference 2j+1 exchanges the two symmetric arms
or the first two letters of row j. Slope and class references are
unmodified row numbers.

For the two evolution instructions (6 and 18), arguments 0, 7 and 8
encode the time in units of 10⁻¹⁰, argument 1 is the Taylor degree and
argument 2 names the slope. In instruction 18 the three low bits of
argument 6 select the output order, the free side and the parity rule.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit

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

def marked : Tr Term := ⟨one,frac 1 16,zero⟩

lemma marked_ok : Edge V y marked := by
  have e : OK y (frac 1 16) (1/16) := by
    simpa using frac_ok (y := y) (m := 1) (by decide : 0 < 16)
  exact ⟨⟨1,1/16,0⟩,⟨one_ok,e,zero_ok⟩,OneMark.through V⟩

def ticks (r : ℕ → ℕ) := r 0 + r 7*65536 + r 8*65536^2

def position (r : ℕ → ℕ) := r 0 + r 2 * 65536

def face (v : Four Term) : Tr Term := ⟨v.a,v.c,v.d⟩

/-- Operations 0–5 give initial estimates and slopes, 6–9 transport estimates,
10–15 build, split and close parity classes, and 16–18 use a marked letter,
extend a slope to a four-letter form, and evolve a joint class. Instruction
19 uses ordered pivots and 21 a marked slope. Instructions 22–24 append
a binary string, starting at the empty product, taking one step from a
supplied estimate, or applying the full series to a supplied product. -/
def action (s : Book) (c : Catalog) (t : Table) (r : ℕ → ℕ) : ℕ → Entry
  | 0 => .form axis
  | 1 => .form (s.offer (r 0)).2
  | 2 => .form (directionForm (s.select (r 0)))
  | 3 => .form (onEnd s.hints)
  | 4 => .edge s.first
  | 5 => .edge (second (s.select (r 0)) (t.sign (r 1)))
  | 6 => .form (choose (evolve (ticks r) (r 1) (t.get (r 2)).slope
      (s.select (r 3)) (s.select (r 4)) (t.sign (r 5))) (r 6))
  | 7 => .form (choose (face (t.four (r 0))) (r 1))
  | 8 => rule s c.contacts t r (c.rules[r 0]?.getD .empty)
  | 9 => .even (s.four c.contacts (r 0)).2
  | 10 => start s (position r) (r 1)
  | 11 => startPair s (t.sign (r 1)) (position r)
  | 12 =>
    let p := c.merge[r 0]?.getD baseRule
    t.join (fun i => r (i+1)) p
  | 13 => t.close r
  | 14 => t.cut r false
  | 15 => t.cut r true
  | 16 => .edge marked
  | 17 =>
    let v := (t.get (r 0)).slope
    .even ⟨one,v.a,v.b,v.c⟩
  | 18 => .form (choose (JointData.evolve (r 6 < 4) (2 ≤ r 6 % 4) (ticks r) (r 1)
      (s.aux (r 9)) (s.select (r 3)) (s.select (r 4)) (s.select (r 5))
      (t.get (r 2)).slope (t.four (r 10)) (t.sign (r 11)) (t.sign (r 12))
      (t.sign (r 13)) (t.sign (r 14))) (r 6))
  | 19 => Pivot.entry s (r 1) ((List.range (r 0)).map fun j => r (j+2))
  | 21 => OrderedMark.q15 s (t.get (r 0)).slope (r 1)
  | 22 => Pulse.price s t r true false
  | 23 => Pulse.price s t r false true
  | 24 => Pulse.price s t r false false
  | _ => empty

variable {w : World} {t : Table} {c : Catalog} {d : PlusFamily}

lemma Live.action (h : Live V s y f) (l : h.Corners c.contacts d)
    (m : MatchWorld V s y w) (g : t.Safe V y w)
    (r : ℕ → ℕ) (j : ℕ) : Right V y w (action s c t r j) := by
  have a := h.box
  match j with
  | 0 => exact axis_ok
  | 1 => exact (h.offer _).lower
  | 2 => exact (h.select _).form
  | 3 => exact h.endpoint
  | 4 => exact h.first
  | 5 => exact second_ok (h.select _) (g.sign _)
  | 6 => exact (evolve_ok a _ _ (g.get _).slope (h.select _) (h.select _) (g.sign _)).choose _
  | 7 => exact (g.four _).face.choose _
  | 8 => exact h.rule l g r _
  | 9 => exact (h.even l _).2
  | 10 => exact m.start _ _
  | 11 => exact m.startPair a (g.sign _) _
  | 12 => exact g.join _ a _
  | 13 => exact g.close _ a m
  | 14 => exact g.cut _ a false
  | 15 => exact g.cut _ a true
  | 16 => exact marked_ok
  | 17 => exact (g.get _).slope.major
  | 18 =>
    exact (JointData.evolve_ok a _ _ _ _ (h.aux _) (h.select _) (h.select _) (h.select _)
      (g.get _).slope (g.four _) (g.sign _) (g.sign _) (g.sign _) (g.sign _)).choose _
  | 19 => exact Pivot.entry_ok h w _ _
  | 20 => exact empty_ok
  | 21 => exact OrderedMark.q15_ok h (g.get _).slope w _
  | 22 => exact Pulse.price_ok h m g r true false
  | 23 => exact Pulse.price_ok h m g r false true
  | 24 => exact Pulse.price_ok h m g r false false
  | _+25 => exact empty_ok

def field (z j : ℕ) := (z >>> (16*j)) % 65536

/-- Decode the arguments of one instruction. Rule zero takes the product
of the all-zero classes on the two disjoint sets. -/
def argument (z j : ℕ) :=
  if z % 32 = 12 then
    let rule := (z >>> 15) % 32
    if j = 0 then rule else
      let k := if rule = 0 then (j-1)/5 else j-1
      (z >>> (20+11*k)) % 2048
  else field (z >>> 20) j

open Reverse

structure Program where
  table : Table
  collect : Ledger → Ledger

def Program.start : Program := ⟨.nil,id⟩

def write (s : Book) (c : Catalog) (p : Program) (z : ℕ) : Program :=
  let i := (z >>> 5) % 1024
  let e := action s c p.table (argument z) (z % 32)
  ⟨p.table.set i (e.store i),fun b => p.collect (e.settle i b)⟩

def run (s : Book) (c : Catalog) := List.foldl (write s c)

def Program.Supported (V : Global adm) (y : ℕ → ℝ) (w : World) (p : Program) :=
  ∃ z, Agrees y z ∧ p.table.Stable V z w ∧
    ∀ b : Ledger, (p.collect b).value y ≤ b.value z

lemma Program.supported_start : Program.Supported V y w .start :=
  ⟨y,fun _ => rfl,Table.stable_nil,fun _ => le_rfl⟩

lemma Live.write (h : Live V s y f) (a : h.Corners c.contacts d)
    (m : ∀ z, Agrees y z → MatchWorld V s z w) {p : Program}
    (g : p.Supported V y w) (r : ℕ) : (write s c p r).Supported V y w := by
  obtain ⟨z,u,b,n⟩ := g
  have e := (h.change u).action (a.change u) (m z u) b.safe (argument r) (r%32)
  have hi : (r >>> 5) % 1024 < 2^10 := Nat.mod_lt _ (by decide)
  obtain ⟨z',u',k,l,q⟩ := e.settle (hi.trans (by decide))
  exact ⟨z',fun i => (u' i).trans (u i),b.set hi k l,fun v => (n _).trans (q v)⟩

lemma Live.run (h : Live V s y f) (a : h.Corners c.contacts d)
    (m : ∀ z, Agrees y z → MatchWorld V s z w) (l : List ℕ) {p : Program}
    (g : p.Supported V y w) : (run s c p l).Supported V y w := by
  induction l generalizing p with
  | nil => exact g
  | cons r l ih => exact ih (h.write a m g r)

end Shannon.Adm.Partition
