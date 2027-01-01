module

public import Shannon.ExtraRows
public import Shannon.CuspRows
public import Shannon.SliceRows
public import Shannon.ParityPairs
public import Shannon.WaveRows
public import Shannon.SignedSlope

@[expose] public section

/-!
# A finite dual certificate for the capset bound

Each row bounds a positive expression by one. Take all logarithmic
tangents at the same reference point, multiply the inequalities by
nonnegative integers and add them. If the proposed upper bound for
the capacity held, it would give one more inequality. The resulting
sum is impossible even after allowing for rounding and for the
coefficients that do not cancel.
-/

namespace Shannon.Axial
open Tensor Target Tangent

namespace Row

def single (i : ℕ) (r : Slice.Rule) : Row :=
  ⟨_, fun b M => Slice.single_ok b M i r⟩

def sectionPair (i j : ℕ) (r : Slice.Rule) (l m : ℕ) : Row :=
  ⟨_, fun b M => Slice.pair_ok b M i j r l m⟩

def projected (i : ℕ) (l : Axes.Lines) (r : Axes.Round)
    (u : Extra.Plan) (rs : List Axes.Round) : Row :=
  ⟨_, fun b M => Extra.plain_ok b M i l r u rs⟩

def tilted (i : ℕ) (l : Axes.Lines) (r : Axes.Round)
    (u : Extra.Plan) (rs : List Axes.Round) : Row :=
  ⟨_, fun b M => Extra.skew_ok b M i l r u rs⟩

def eleven (i : ℕ) (l : Cusp.Lines) (r : Axes.Round) (rs : List Axes.Round) : Row :=
  ⟨_, fun b M => Cusp.row_ok b M i l r rs⟩

def paired (d : Masks.Table) (steps route : List ℕ)
    (pairs : List Axes.Round) : Row :=
  ⟨_, fun b M => Masks.paired_ok b M d steps route pairs⟩

def square (i j k l p q r s : ℕ) : Row :=
  ⟨_, fun b M => squareRow_ok b M i j k l p q r s⟩

def quad (i j k : ℕ) (l : Option ℕ) (p r : Axes.Power) (q s t : ℕ) : Row :=
  ⟨_, fun b M => quadRow_ok b M i j k l p r q s t⟩

def slope (p : Wave.Masks.Program) : Row :=
  ⟨_, fun b M => Wave.slopeRow_ok b M p⟩

def firstSlope (p : Wave.Masks.Program) : Row :=
  ⟨_, fun b M => Wave.secantRow_ok b M p⟩

def score (s : Wave.Test) : Row :=
  ⟨_, fun b M => Wave.scoreRow_ok b M s⟩

def average (s : Wave.Test) (n m : ℕ) : Row :=
  ⟨_, fun b M => Wave.averageRow_ok b M s n m⟩

end Row

variable (b : Book)

/-- A checked inequality holds for every choice of contacts in the proof. -/
def Checked (t : Bill) : Prop := ∀ M : Market, t.Sound (M.delta b)

def subtotal : List (ℕ × Row) → Bill
  | [] => Bill.zero
  | (n, r) :: rs => (Bill.pay n (r.price b)).plus (subtotal rs)

theorem subtotal_checked (rs : List (ℕ × Row)) : Checked b (subtotal b rs) := by
  intro M
  induction rs with
  | nil => exact Bill.sound_zero
  | cons r rs ih =>
    obtain ⟨n, r⟩ := r
    exact (Bill.sound_pay n (r.valid b M) le_rfl).plus ih

/-- Store the inequality together with its proof so the list of batches
only needs to be given once. -/
abbrev Certified := { t : Bill // Checked b t }

deriving instance DecidableEq for Columns, Bill
deriving instance Lean.ToExpr for Columns
deriving instance Lean.ToExpr for Bill

/-- Evaluation supplies a candidate subtotal. The kernel checks the
equality before the next batch can use the result. -/
def certify (rs : List (ℕ × Row)) (t : Bill) (h : subtotal b rs = t) :
    Certified b := ⟨t, h ▸ subtotal_checked b rs⟩

def combine : List (Certified b) → Certified b
  | [] => ⟨Bill.zero, fun _ => Bill.sound_zero⟩
  | p :: ps =>
    let q := combine ps
    ⟨p.val.plus q.val, fun M => (p.property M).plus (q.property M)⟩

/-- Add the comparison `capacity C3 * (d / n) ≤ 1` supplied by the
hypothetical upper bound. -/
def withTarget (wt n d : ℕ) (t : Bill) :=
  t.plus (Bill.pay wt (b.direct 3 * Price.fixed d n))

theorem lower_bound {b : Book} (p : Certified b) (wt : ℕ)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n : ℝ) / d ≤ 9 / 4)
    (done : (withTarget b wt n d p.val).wins = true) : (n : ℝ) / d < capacity C3 := by
  by_contra! he
  obtain ⟨M⟩ := market (he.trans high)
  have h : capacity C3 * ((d : ℝ) / n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp he
  have g := Bill.sound_pay wt ((M.gamma b).mul (M.fixed b hd hn)) h
  exact Bill.Sound.no_win (M.bounded b) ((p.property M).plus g) done

end Shannon.Axial
