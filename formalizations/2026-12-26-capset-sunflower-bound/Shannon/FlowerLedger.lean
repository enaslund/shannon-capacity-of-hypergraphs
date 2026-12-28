module

public import Shannon.FlowerGeometry
public import Shannon.FlowerLayout

@[expose] public section

/-!
# Checked subtotals

The kernel checks each list of inequalities separately. A subtotal
contains all the coefficients, in the same packed representation as the
original computation. The composition step then uses just their sums.
-/

namespace Shannon.Flower.Wide
open Tensor Target
open Tangent (Bill)

def Checked (b : Book) (t : Bill) := ∀ M : Panel b, t.Sound M.delta

lemma Checked.plus {b : Book} {u v : Bill} (hu : Checked b u) (hv : Checked b v) :
    Checked b (u.plus v) := fun M => (hu M).plus (hv M)

/-- A format for literal witnesses of a subtotal. The explicit projections
allow the use of `eval%` to suggest a witness. The proof of `check` requires
independent kernel reduction of the comparison with this witness. -/
abbrev BillData := ℕ × ℕ × ℕ × ℕ × ℕ

def asData (u : Bill) : BillData :=
  (u.credit,u.debit,u.terms.pos,u.terms.neg,u.terms.top)

def asBill (p : BillData) : Bill :=
  let (a,b,c,d,e) := p
  ⟨a,b,c,d,e⟩

def agrees (a b : Bill) : Bool :=
  a.credit == b.credit && a.debit == b.debit && a.terms.top == b.terms.top &&
  a.terms.pos == b.terms.pos && a.terms.neg == b.terms.neg

private lemma agrees_eq {a b : Bill} (h : agrees a b) : a = b := by
  rcases a with ⟨_,_,⟨_,_,_⟩⟩
  rcases b with ⟨_,_,⟨_,_,_⟩⟩
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

variable {α : Type} (price : Book → α → Quote) (b : Book)

def batch : List (ℕ × α) → Bill
  | [] => .zero
  | (n,a)::l => ((price b a).pay n).plus (batch l)

def confirms (l : List (ℕ × α)) (z : Bill) := agrees (batch price b l) z

theorem check (good : ∀ (M : Panel b) a, M.L (price b a) 1)
    (l : List (ℕ × α)) (t : Bill) (done : confirms price b l t) : Checked b t := by
  rw [← agrees_eq (a := batch price b l) done]
  clear done
  intro M
  induction l with
  | nil => exact Bill.sound_zero
  | cons v l ih =>
    obtain ⟨n,a⟩ := v
    exact ((good M a).pay n le_rfl).plus ih

/-- Add the transaction arising from a hypothetical upper bound. -/
def withTarget (b : Book) (wt n d : ℕ) (t : Bill) :=
  t.plus (((b.point 3)*Quote.ratio d n).pay wt)

theorem lower {b : Book} {t : Bill} (ht : Checked b t) (wt : ℕ)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 2)
    (checked : (withTarget b wt n d t).wins = true) :
    (n:ℝ)/d < capacity S2 := by
  by_contra! he
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  obtain ⟨g⟩ := geometry V
  have upper : S V 1 1 ≤ 2 := by
    rw [congrFun (section_one V) 1,Binary.exact_sunflower]
    exact he.trans high
  obtain ⟨M⟩ := Panel.make b g upper
  have h : S M.V 1 1 * ((d:ℝ)/n) ≤ 1 := by
    rw [congrFun (section_one M.V) 1,Binary.exact_sunflower,← mul_div_assoc,
      div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp he
  have p := (M.sigma.mul (Quote.Valid.ratio (m := d) hn)).pay wt h
  exact Bill.Sound.no_win M.bounded ((ht M).plus p) checked

end Shannon.Flower.Wide
