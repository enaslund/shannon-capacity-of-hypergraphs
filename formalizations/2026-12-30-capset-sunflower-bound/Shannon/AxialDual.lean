module

public import Shannon.ExtraRows
public import Shannon.SlicePair
public import Shannon.ContactRows
public import Shannon.ParityPairs
public import Shannon.WaveRows
public import Shannon.WaveScore
public import Shannon.SignedSlope
public import Shannon.BillChange
public import Shannon.Subtotal

@[expose] public section

/-!
# A finite dual certificate for the capset bound

Each row yields an expression bounded above by one. Rows can be
linearized at different rational points. Translate the resulting
inequalities to a common point before combining them. The final row
is conditional on an upper bound for the capacity. A strictly positive
balance after accounting for rounding and all uncancelled coefficients
rules out that upper bound.
-/

namespace Shannon.Axial
open Tensor Target Tangent Subtotal

inductive Row where
  | basic (r : LocalRow)
  | single (i : ℕ) (r : Slice.Rule)
  | sectionPair (i j : ℕ) (r : Slice.Rule) (l m : ℕ)
  | axes (i : ℕ) (l : Axes.Lines) (rs : List Axes.Round)
  | basis (i : ℕ) (l : Axes.Lines) (rs : List Axes.Round)
  | projected (i : ℕ) (l : Axes.Lines) (r : Axes.Round) (u : Extra.Plan) (rs : List Axes.Round)
  | tilted (i : ℕ) (l : Axes.Lines) (r : Axes.Round) (u : Extra.Plan) (rs : List Axes.Round)
  | parity (d : Masks.Table) (steps : List ℕ)
  | paired (d : Masks.Table) (steps route : List ℕ) (pairs : List Axes.Round)
  | order (i j k l : ℕ)
  | square (i j k l p q r s : ℕ)
  | quad (i j k : ℕ) (l : Option ℕ) (p r : SectionPrice) (q s t : ℕ)
  | slope (p : Wave.Masks.Program)
  | score (p r r₂ r₃ : Wave.Masks.Program) (s : List ℕ) (q : Wave.Masks.Program) (u v : Wave.Lift)

variable (b : Book)

def Row.price : Row → Price
  | .basic r => LocalRow.price b r
  | .single i r => Slice.single b i r
  | .sectionPair i j r l m => Slice.pair b i j r l m
  | .axes i l rs => Axes.row b i l rs
  | .basis i l rs => Basis.row b i l rs
  | .projected i l r u rs => Extra.plain b i l r u rs
  | .tilted i l r u rs => Extra.skew b i l r u rs
  | .parity d ss => Masks.price b d ss
  | .paired d ss r p => Masks.paired b d ss r p
  | .order i j k l => fourRow b i j k l
  | .square i j k l p q r s => squareRow b i j k l p q r s
  | .quad i j k l p r q s t => quadRow b i j k l p r q s t
  | .slope p => Wave.slopeRow b p
  | .score p r r₂ r₃ s q u v => Wave.scoreRow b p r r₂ r₃ s q u v

theorem Row.valid (M : Market) (r : Row) : M.Valid b (r.price b) 1 := by
  cases r with
  | basic r => exact LocalRow.valid b M r
  | single i r => exact Slice.single_ok b M i r
  | sectionPair i j r l m => exact Slice.pair_ok b M i j r l m
  | axes i l rs => exact Axes.valid b M i l rs
  | basis i l rs => exact Basis.valid b M i l rs
  | projected i l r u rs => exact Extra.plain_ok b M i l r u rs
  | tilted i l r u rs => exact Extra.skew_ok b M i l r u rs
  | parity d ss => exact Masks.valid b M d ss
  | paired d ss r p => exact Masks.paired_ok b M d ss r p
  | order i j k l => exact fourRow_ok b M i j k l
  | square i j k l p q r s => exact squareRow_ok b M i j k l p q r s
  | quad i j k l p r q s t => exact quadRow_ok b M i j k l p r q s t
  | slope p => exact Wave.slopeRow_ok b M p
  | score p r r₂ r₃ s q u v => exact Wave.scoreRow_ok b M p r r₂ r₃ s q u v

def Checked (t : Bill) := ∀ M : Market, t.Sound (M.delta b)

lemma Checked.plus {b : Book} {p q : Bill} (h : Checked b p) (g : Checked b q) :
    Checked b (p.plus q) := fun M => (h M).plus (g M)

lemma ref_pos (i : ℕ) : 0 < ref b i :=
  lt_of_lt_of_le (by decide : 0 < scale/1000) (le_max_left _ _)

lemma Checked.rebase {s : Book} {p : Bill} (h : Checked s p) :
    Checked b (p.rebase (ref b) (ref s)) := by
  intro M
  apply (h M).rebase (ref_pos b) (ref_pos s)
  intro i
  have a : (0:ℝ) < ref b i := by exact_mod_cast ref_pos b i
  have c : (0:ℝ) < ref s i := by exact_mod_cast ref_pos s i
  rw [Panel.delta,Panel.delta,Real.log_div c.ne' Price.scale_pos.ne',
    Real.log_div a.ne' Price.scale_pos.ne']
  ring

/-- A list of comparisons at one reference point. -/
structure Group where
  point : Book
  rows : List (ℕ × Row)

def subtotal : List Group → Bill
  | [] => Bill.zero
  | g::l =>
    let p := batch (Row.price g.point) g.rows
    (p.rebase (ref b) (ref g.point)).plus (subtotal l)

theorem check (l : List Group) (t : Bill) (done : agrees (subtotal b l) t) : Checked b t := by
  rw [← agrees_eq (a := subtotal b l) done]
  clear done
  induction l with
  | nil => exact fun _ => Bill.sound_zero
  | cons g l ih =>
    have h : Checked g.point (batch (Row.price g.point) g.rows) :=
      fun M => M.cost g.point _ (Row.valid g.point M) g.rows
    exact (h.rebase b).plus ih

def withTarget (wt n d : ℕ) (t : Bill) :=
  t.plus (Bill.pay wt (Price.direct (ref b) 3 * Price.fixed d n))

theorem lower_bound {b : Book} {p : Bill} (proof : Checked b p) (wt : ℕ)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 9/4)
    (done : (withTarget b wt n d p).wins = true) : (n:ℝ)/d < capacity C3 := by
  by_contra! he
  obtain ⟨M⟩ := market (he.trans high)
  have h : capacity C3 * ((d:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp he
  have g := Bill.sound_pay wt ((M.gamma b).mul (M.fixed b hd hn)) h
  exact Bill.Sound.no_win (M.bounded b) ((proof M).plus g) done

end Shannon.Axial
