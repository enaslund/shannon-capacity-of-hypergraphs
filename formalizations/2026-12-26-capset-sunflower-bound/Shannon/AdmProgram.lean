module

public import Shannon.AdmRules
public import Shannon.AdmJointArithmetic
public import Shannon.OneMarkRate

@[expose] public section

/-!
# Instructions for the signed certificate

The first five bits encode an operation, the next thirteen its
destination, and successive 16-bit fields the arguments of `action`.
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
extend a slope to a four-letter form, and evolve a joint class. -/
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
    let p := c.merge[r 0]?.getD (0,.leaf 0)
    t.join (fun i => r (i+1)) p.1 p.2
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
  | 12 => exact g.join _ a _ _
  | 13 => exact g.close _ a m
  | 14 => exact g.cut _ a false
  | 15 => exact g.cut _ a true
  | 16 => exact marked_ok
  | 17 => exact (g.get _).slope.major
  | 18 =>
    exact (JointData.evolve_ok a _ _ _ _ (h.aux _) (h.select _) (h.select _) (h.select _)
      (g.get _).slope (g.four _) (g.sign _) (g.sign _) (g.sign _) (g.sign _)).choose _
  | _+19 => exact empty_ok

def field (z j : ℕ) := (z >>> (16*j)) % 65536

def write (s : Book) (c : Catalog) (t : Table) (z : ℕ) :=
  t.set ((z >>> 5) % 8192) (action s c t (field (z >>> 18)) (z % 32)) 13

def run (s : Book) (c : Catalog) := List.foldl (write s c)

lemma Live.run (h : Live V s y f) (a : h.Corners c.contacts d)
    (m : MatchWorld V s y w) (l : List ℕ) (g : t.Safe V y w) :
    (run s c t l).Safe V y w := by
  induction l generalizing t with
  | nil => exact g
  | cons z l ih => exact ih (g.set (h.action a m g _ _) _ _)

end Shannon.Adm.Partition
