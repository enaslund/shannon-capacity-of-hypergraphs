module

public import CompleteGraph.Sampling
public import Mathlib.Algebra.Field.MinimalAxioms

@[expose] public section

/-!
# Projective columns over the field of four elements

The names a and b stand for the two roots of X² + X + 1. We use
tables so the kernel can check all local identities by reduction.
-/

namespace Shannon.Complete.Trial

inductive E where
  | o | i | a | b
  deriving DecidableEq, Repr

namespace E
instance : Fintype E := ⟨{o,i,a,b}, by intro x; cases x <;> simp⟩

def plus : E → E → E
  | o, x | x, o => x
  | i, i | a, a | b, b => o
  | i, a | a, i => b
  | i, b | b, i => a
  | a, b | b, a => i

def times : E → E → E
  | o, _ | _, o => o
  | i, x | x, i => x
  | a, a => b
  | b, b => a
  | a, b | b, a => i

def inv : E → E
  | o => o
  | i => i
  | a => b
  | b => a

instance : Add E := ⟨plus⟩
instance : Mul E := ⟨times⟩
instance : Zero E := ⟨o⟩
instance : One E := ⟨i⟩
instance : Inv E := ⟨inv⟩
instance : Neg E := ⟨id⟩

instance : Field E := Field.ofMinimalAxioms E (by decide) (by decide) (by decide)
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨o,i,by decide⟩

theorem twice (x : E) : x+x = 0 := by revert x; decide

def digit (n : ℕ) : E :=
  match n % 4 with
  | 0 => o
  | 1 => i
  | 2 => a
  | _ => b

end E

structure Vec where
  x : E
  y : E
  z : E
  deriving DecidableEq

open E in
def column (long : Bool) (c : Color) : Vec :=
  match long, c.val with
  | false, 1 => ⟨i,o,o⟩
  | false, 2 => ⟨o,i,o⟩
  | false, 3 => ⟨i,i,o⟩
  | false, 4 => ⟨a,i,o⟩
  | false, 5 => ⟨b,i,o⟩
  | true, 1 => ⟨i,o,o⟩
  | true, 2 => ⟨o,i,o⟩
  | true, 3 => ⟨o,o,i⟩
  | true, 4 => ⟨i,i,i⟩
  | true, 5 => ⟨i,a,b⟩
  | true, 6 => ⟨i,b,a⟩
  | _, _ => ⟨o,o,o⟩

def width (long : Bool) : ℕ := if long then 3 else 2

def Vec.dot (u v : Vec) := u.x*v.x + u.y*v.y + u.z*v.z

def decode (n : ℕ) : Vec := ⟨E.digit n,E.digit (n >>> 2),E.digit (n >>> 4)⟩

/-- A matrix in three rows of six bits each. The last row and column
may be ignored for a short direction. -/
def act (m : ℕ) (v : Vec) : Vec :=
  ⟨(decode m).dot v, (decode (m >>> 6)).dot v, (decode (m >>> 12)).dot v⟩

def xy (p q : Vec) := p.x*q.x + p.y*q.y
def xz (p r : Vec) := p.x*r.x + p.y*r.y
def yz (q r : Vec) := q.x*r.x + q.y*r.z

/-- Conditions on the three projected directions at the anchor. -/
def AtMark (p q r : Vec) : Prop := xy p q = 1 ∧ xz p r = 1 ∧ yz q r = 1

/-- Conditions on an ordinary row, relative to the marked one.
The first three equalities kill repeated ordinary letters. The last
three make the two surviving terms at a repeated anchor cancel. -/
def ValidRow (p q r l m s : Vec) : Prop :=
  xy l m = 0 ∧ xz l s = 0 ∧ yz m s = 0 ∧
  xy l q = xz l r ∧ xy p m = yz m r ∧ xz p s = yz q s

instance (p q r : Vec) : Decidable (AtMark p q r) := by unfold AtMark; infer_instance
instance (p q r l m s : Vec) : Decidable (ValidRow p q r l m s) := by
  unfold ValidRow
  infer_instance

end Shannon.Complete.Trial
