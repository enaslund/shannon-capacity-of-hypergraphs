module

public import Shannon.Columns
public import Shannon.LogGrid
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Positive Laurent expressions

Coefficients are pairs of natural numbers. The exponents of the
unknowns are accumulated as packed integer columns. The two parts of
a monomial are kept separate until the weighted AM–GM step.
-/

@[expose] public section
namespace Shannon.Laurent
open Real Filter

abbrev Point := ℕ → ℝ
def Positive (x : Point) := ∀ i, 0 < x i

def radix : ℕ := 2^64

def item (i : ℕ) : Columns := ⟨radix^i, 0, 1⟩

/-- An expression involves only finitely many variables. Its columns
give the stated linear form for every sufficiently large width. -/
def Linear (x : Point) (c : Columns) (v : ℝ) : Prop :=
  ∀ᶠ n in atTop, Columns.Value radix n (log ∘ x) c v

variable {x : Point} {c d : Columns} {u v : ℝ}

lemma linear_zero : Linear x .zero 0 := .of_forall fun _ => Columns.value_zero

lemma linear_item (i : ℕ) : Linear x (item i) (log (x i)) := by
  filter_upwards [eventually_gt_atTop i] with n hn
  simpa [item] using Columns.value_item (radix := radix) (x := log ∘ x) hn 1

lemma Linear.add (h : Linear x c u) (k : Linear x d v) :
    Linear x (c.add d) (u+v) := by
  filter_upwards [h,k] with n hn kn using hn.add kn

lemma Linear.times (h : Linear x c u) (m : ℕ) : Linear x (c.times m) (m*u) := by
  filter_upwards [h] with n hn using hn.times _

lemma Linear.neg (h : Linear x c u) : Linear x c.neg (-u) := by
  filter_upwards [h] with n hn using hn.neg

lemma Linear.cancel (h : Linear x c u) (b : c.bound < radix) (e : c.credit = c.debit) :
    u = 0 := by
  obtain ⟨_,hn⟩ := h.exists
  exact hn.cancel b e

inductive Term
  | rat (a b : ℕ)
  | var (i : ℕ)
  | inv (i : ℕ)
  | mul (t u : Term)

namespace Term
instance : Mul Term := ⟨mul⟩
instance : One Term := ⟨rat 1 1⟩

noncomputable def eval (x : Point) : Term → ℝ
  | rat a b => a / (b:ℝ)
  | var i => x i
  | inv i => (x i)⁻¹
  | mul t u => eval x t * eval x u

@[simp] lemma eval_one : eval x 1 = 1 := by change (↑(1:ℕ) : ℝ) / ↑(1:ℕ) = 1; simp
@[simp] lemma eval_mul (t u : Term) : eval x (t * u) = eval x t * eval x u := rfl

lemma nonneg (hx : Positive x) (t : Term) : 0 ≤ eval x t := by
  induction t with
  | rat a b => exact div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  | var i => exact (hx i).le
  | inv i => exact (inv_pos.mpr (hx i)).le
  | mul _ _ h g => exact mul_nonneg h g

def num : Term → ℕ
  | rat a _ => a
  | mul t u => num t * num u
  | _ => 1

def den : Term → ℕ
  | rat _ b => b
  | mul t u => den t * den u
  | _ => 1

def columns : Term → Columns
  | rat _ _ => .zero
  | var i => item i
  | inv i => (item i).neg
  | mul t u => (columns t).add (columns u)

lemma represents (hx : Positive x) (t : Term) :
    ∃ z, Linear x t.columns z ∧ eval x t = t.num / (t.den:ℝ) * exp z := by
  induction t with
  | rat a b => exact ⟨0, linear_zero, by simp [eval,num,den]⟩
  | var i => exact ⟨_, linear_item i, by simp [eval,num,den,exp_log (hx i)]⟩
  | inv i => exact ⟨_, (linear_item i).neg, by simp [eval,num,den,exp_neg,exp_log (hx i)]⟩
  | mul t u h k =>
    obtain ⟨s,h,e⟩ := h
    obtain ⟨v,k,f⟩ := k
    refine ⟨_,h.add k,?_⟩
    rw [eval, e, f, num, den, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, exp_add]
    ring

end Term

/-- Distributive expansion only needs scaling by a single monomial. -/
inductive Poly
  | zero
  | unit
  | add (p q : Poly)
  | scale (t : Term) (p : Poly)

namespace Poly
instance : Add Poly := ⟨add⟩
instance : Zero Poly := ⟨zero⟩
instance : One Poly := ⟨unit⟩
instance : SMul Term Poly := ⟨scale⟩

def single (t : Term) : Poly := t • (1:Poly)

noncomputable def eval (x : Point) : Poly → ℝ
  | zero => 0
  | unit => 1
  | add p q => eval x p + eval x q
  | scale t p => t.eval x * eval x p

@[simp] lemma eval_zero : eval x 0 = 0 := rfl
@[simp] lemma eval_one : eval x 1 = 1 := rfl
@[simp] lemma eval_add (p q : Poly) : eval x (p+q) = eval x p + eval x q := rfl
@[simp] lemma eval_scale (t : Term) (p : Poly) : eval x (t • p) = t.eval x * eval x p := rfl
@[simp] lemma eval_single (t : Term) : eval x (single t) = t.eval x := by simp [single]

lemma nonneg (hx : Positive x) (p : Poly) : 0 ≤ eval x p := by
  induction p with
  | zero => exact le_rfl
  | unit => exact zero_le_one
  | add _ _ h g => exact add_nonneg h g
  | scale t _ h => exact mul_nonneg (t.nonneg hx) h

/-- Pass the common product down the tree only once. -/
def terms : Poly → Term → List Term
  | zero, _ => []
  | unit, t => [t]
  | add p q, t => terms p t ++ terms q t
  | scale u p, t => terms p (t*u)

lemma sum_terms (x : Point) (p : Poly) (t : Term) :
    ((terms p t).map (Term.eval x)).sum = t.eval x * eval x p := by
  induction p generalizing t with
  | zero | unit => simp [terms,eval]
  | add _ _ f g => simp only [terms,List.map_append,List.sum_append,f,g,eval,mul_add]
  | scale _ _ h => rw [terms, h, Term.eval_mul, eval, mul_assoc]

end Poly
end Shannon.Laurent
