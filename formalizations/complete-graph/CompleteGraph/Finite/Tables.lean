module

public import CompleteGraph.Finite.Roles
public import CompleteGraph.Arms.Exponential

@[expose] public section

/-!
# Integer certificates for finite columns

A ticket fixes the three marked column lists, their orientation and
their mass. Each bill fixes a slot share, a point-indicator price,
an upper bound on its negative logarithm, reference masses and log
factors indexed by the shape and the marked color.
-/

namespace Shannon.Complete.FiniteColumns
open Trial Arms.Numeric
open Trial.Table (total sumN)

def unit : ℕ := 10^12
def grid : ℕ := 10^16
def denTrials : ℕ := 120 * 10^7
def output : ℕ := 10^12

variable {n s : ℕ}

structure Palette (n s : ℕ) where
  long : Fin s → Bool
  base : Fin s → Painting n

def paint (k : ℕ) : Painting n := fun i => Fin.ofNat 7 ((k >>> (3*i.val)) % 8)

def lane (shape : Fin s) (mark : Color) (colors matrix : ℕ) : Lane (Fin s) :=
  ⟨shape,mark,fun i => Fin.ofNat 7 ((colors >>> (3*i.val)) % 8),matrix⟩

structure Ticket (s : ℕ) where
  mass : ℕ
  turn : ℕ
  left : Lane (Fin s)
  middle : Lane (Fin s)
  right : Lane (Fin s)

abbrev Deck (s : ℕ) := List (Ticket s)
abbrev Side (s : ℕ) := Ticket s → Lane (Fin s)

structure Bill (s : ℕ) where
  share : ℕ
  price : ℕ
  expense : ℕ
  amounts : Fin s → ℕ
  factors : Fin s → ℕ

variable (P : Palette n s) (d : Deck s) (f : Side s) (B : Bill s)

def Histogram (l : Lane (Fin s)) :=
  ∀ c, count (n := n) (raw l) c = count (P.base l.shape) c

def Good (t : Ticket s) :=
  Histogram P t.left ∧ Histogram P t.middle ∧ Histogram P t.right ∧
    order P.long t.turn t.left t.middle t.right

def logFactor (i : Fin s) (c : Color) := ((B.factors i) >>> (60*c.val)) % 2^60

def markMass (i : Fin s) (c : Color) :=
  total d fun t => if (f t).shape = i ∧ (f t).mark = c then t.mass else 0

def Balanced :=
  ∀ i c, logFactor B i c ≤ 4*scale ∧
    n * den * grid * markMass d f i c ≤
      denTrials * B.amounts i * count (P.base i) c * lo (logFactor B i c)

def paid (i : Fin s) :=
  B.amounts i * (height (P.long i) (P.base i) * (unit-B.price) +
    (n-count (P.base i) 0) * B.price)

def Affordable :=
  0 < B.price ∧ B.price ≤ unit ∧ B.expense ≤ 4*scale ∧
  unit * den ≤ B.price * lo B.expense ∧ sumN (paid P B) ≤ grid * unit

def logTotal := total d fun t => t.mass * logFactor B (f t).shape (f t).mark

def overhead (A B C : Bill s) :=
  max (max (A.share * A.expense) (B.share * B.expense)) (C.share * C.expense)

def totalCharge (A B C : Bill s) :=
  A.share * logTotal d Ticket.left A + B.share * logTotal d Ticket.middle B +
    C.share * logTotal d Ticket.right C

def Verified (A B C : Bill s) (x goal : ℕ) :=
  total d Ticket.mass = denTrials ∧ A.share+B.share+C.share = unit ∧
  totalCharge d A B C + denTrials * overhead A B C ≤ unit * denTrials * x ∧
  x ≤ 4*scale ∧ hi x * output < goal * den

instance (l : Lane (Fin s)) : Decidable (Histogram P l) := by
  unfold Histogram
  infer_instance
instance (t : Ticket s) : Decidable (Good P t) := by unfold Good; infer_instance
instance : Decidable (Balanced P d f B) := by unfold Balanced; infer_instance
instance : Decidable (Affordable P B) := by unfold Affordable; infer_instance
instance (A B C : Bill s) (x goal : ℕ) : Decidable (Verified d A B C x goal) := by
  unfold Verified
  infer_instance

structure Checked (A B C : Bill s) (x goal : ℕ) : Prop where
  rows : d.all (fun t => decide (Good P t)) = true
  first : Balanced P d Ticket.left A
  second : Balanced P d Ticket.middle B
  third : Balanced P d Ticket.right C
  prices : Affordable P A ∧ Affordable P B ∧ Affordable P C
  final : Verified d A B C x goal

end Shannon.Complete.FiniteColumns
