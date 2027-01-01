module

public import CompleteGraph.ColorTest

@[expose] public section

/-!
# Integer checks for a mixture of column tests

Counts are out of 30. The reference masses and the likelihood factors
are scaled by 10¹⁶. The deck weights use a common denominator of
120·10⁷ to allow splitting a pattern among equal counts and exchanging
the two short slots.
-/

namespace Shannon.Complete.Trial.Table

abbrev Shape := Fin 22

def long (s : Shape) := decide (16 ≤ s.val)

def scale : ℕ := 10^16
def den : ℕ := 120*10^7

/-- Counts in five-bit fields and (factor minus one) in 64-bit fields. -/
structure Profile where
  counts : ℕ
  weight : ℕ
  prices : ℕ

abbrev Profiles := Shape → Profile

def count (P : Profiles) (s : Shape) (c : Color) :=
  ((P s).counts >>> (5*c.val)) % 32

def charge (P : Profiles) (s : Shape) (c : Color) :=
  (((P s).prices >>> (64*c.val)) % 2^64) + 1

def amount (P : Profiles) (b : Bool) (s : Shape) :=
  if long s = b then (P s).weight else 0

/-- Each ordinary color has three bits. A color of zero is an erasure. -/
def lane (s : Shape) (c : Color) (colors matrix : ℕ) : Lane Shape :=
  ⟨s,c,fun i => Fin.ofNat 7 ((colors >>> (3*i.val)) % 8),matrix⟩

structure Ticket where
  mass : ℕ
  a : Lane Shape
  b : Lane Shape
  c : Lane Shape

abbrev Deck := List Ticket
abbrev Side := Ticket → Lane Shape

def total {α : Type} (l : List α) (f : α → ℕ) := (l.map f).sum
def sumN {n : ℕ} (f : Fin n → ℕ) := (List.ofFn f).sum

theorem sumN_eq {n : ℕ} (f : Fin n → ℕ) : sumN f = ∑ i, f i := List.sum_ofFn

theorem total_eq {α : Type} (l : List α) (f : α → ℕ) :
    total l f = ∑ i, f (l.get i) := by
  unfold total
  conv_lhs => arg 1; arg 2; rw [← List.ofFn_get l]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

def Counts (P : Profiles) := ∀ s, sumN (count P s) = 30

def Histogram (P : Profiles) (l : Lane Shape) :=
  ∀ c : Color, sumN (fun i => if l.row i = c then 1 else 0) = count P l.shape c

def Good (P : Profiles) (t : Ticket) :=
  Histogram P t.a ∧ Histogram P t.b ∧ Histogram P t.c ∧ Valid long t.a t.b t.c

def markMass (d : Deck) (side : Side) (s : Shape) (c : Color) :=
  total d fun t => if (side t).shape = s ∧ (side t).mark = c then t.mass else 0

def Balance (P : Profiles) (d : Deck) (side : Side) (b : Bool) :=
  ∀ s c, 30 * scale^2 * markMass d side s c ≤
    den * amount P b s * count P s c * charge P s c

def term (P : Profiles) (t : Ticket) :=
  t.mass * (charge P t.a.shape t.a.mark * charge P t.b.shape t.b.mark *
    charge P t.c.shape t.c.mark)

def H (P : Profiles) (b : Bool) := sumN fun s => amount P b s * width (long s)
def U (P : Profiles) (b : Bool) := sumN fun s => amount P b s * (30-count P s 0)
def HH (P : Profiles) := H P false + H P false + H P true
def UU (P : Profiles) := U P false + U P false + U P true

/-- The two slope comparisons keep the total cost at most three
for every n ≥ 4. The final comparison bounds the cubic moment. -/
def Arithmetic (P : Profiles) (d : Deck) :=
  total d Ticket.mass = den ∧ 0 < H P false ∧ 0 < H P true ∧
  HH P * 30 * 10^8 + UU P * 123458313 ≤ 3 * scale * 30 * 10^8 ∧
  UU P * 24691662611 ≤ HH P * 30 * 10^10 ∧
  total d (term P) * 10^17 ≤ den * scale^3 * 42106768139 * 123458313

instance (P : Profiles) : Decidable (Counts P) := by unfold Counts; infer_instance
instance (P : Profiles) (l : Lane Shape) : Decidable (Histogram P l) := by
  unfold Histogram
  infer_instance
instance (P : Profiles) (t : Ticket) : Decidable (Good P t) := by unfold Good; infer_instance
instance (P : Profiles) (d : Deck) (side : Side) (b : Bool) :
    Decidable (Balance P d side b) := by unfold Balance; infer_instance
instance (P : Profiles) (d : Deck) : Decidable (Arithmetic P d) := by
  unfold Arithmetic
  infer_instance

structure Checked (P : Profiles) (d : Deck) : Prop where
  counts : Counts P
  rows : d.all (fun t => decide (Good P t)) = true
  left : Balance P d Ticket.a false
  middle : Balance P d Ticket.b false
  right : Balance P d Ticket.c true
  arithmetic : Arithmetic P d

end Shannon.Complete.Trial.Table
