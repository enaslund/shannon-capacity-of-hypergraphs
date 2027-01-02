module

public import Shannon.Laurent

/-!
# Integer weighted AM–GM

For a term T = c Xᵛ with multiplicity m in a row of total weight N,
use m log(N T/m) ≤ N T − m. Summing over a row cancels the right
side up to N(∑ T − 1) ≤ 0. We keep a lower bound on the constant
part and the exact coefficient vector of the logarithms of X.
-/

@[expose] public section
namespace Shannon.Laurent
open Real LogGrid

structure Bill where
  valid : Bool
  weight : ℕ
  score : ℕ
  columns : Columns

namespace Bill

def empty : Bill := ⟨true,0,0,.zero⟩

def add (p q : Bill) : Bill :=
  ⟨p.valid && q.valid, p.weight + q.weight, p.score + q.score, p.columns.add q.columns⟩

def guard (p : Bill) (b : Bool) : Bill := { p with valid := b && p.valid }

def pay (n : ℕ) (t : Term) (m k : ℕ) : Bill :=
  ⟨check (t.num*n) (t.den*m) k, m, k*m, t.columns.times m⟩

/-- Little endian. Each payment uses 56 bits for m and 80 for k. -/
def collect (n : ℕ) : List Term → ℕ → Bill
  | [], a => empty.guard (a == 0)
  | t :: ts, a => (pay n t (a / 2^80 % 2^56) (a % 2^80)).add (collect n ts (a / 2^136))

def row (p : Poly) (n a : ℕ) : Bill :=
  let z := collect n (p.terms 1) a
  z.guard (z.weight == n)

def wins (p : Bill) : Bool :=
  p.valid && decide (p.columns.bound < radix) && (p.columns.credit == p.columns.debit) &&
    decide (offset * p.weight < p.score)

noncomputable section

def balance (p : Bill) : ℝ := (p.score - offset * (p.weight:ℝ)) * LogGrid.unit roots

/-- A successful bill is a certified lower bound on v. -/
def Bounds (x : Point) (p : Bill) (v : ℝ) :=
  p.valid → ∃ z, Linear x p.columns z ∧ z + p.balance ≤ v

variable {x : Point} {p q : Bill} {u v : ℝ}

lemma empty_bounds : Bounds x empty 0 :=
  fun _ => ⟨0,linear_zero,by simp [empty,balance]⟩

lemma Bounds.add (hp : Bounds x p u) (hq : Bounds x q v) :
    Bounds x (p.add q) (u + v) := by
  intro h
  obtain ⟨a,ha,ea⟩ := hp (Bool.and_eq_true_iff.mp h).1
  obtain ⟨b,hb,eb⟩ := hq (Bool.and_eq_true_iff.mp h).2
  refine ⟨_,ha.add hb,?_⟩
  have e : (p.add q).balance = p.balance + q.balance := by
    simp only [balance,Bill.add,Nat.cast_add]
    ring
  rw [e]
  linarith

lemma Bounds.combine (hp : Bounds x p 0) (hq : Bounds x q 0) : Bounds x (p.add q) 0 :=
  by simpa using hp.add hq

lemma Bounds.guard {b : Bool} (hp : b → Bounds x p v) : Bounds x (p.guard b) v := by
  intro h
  exact hp (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2

lemma Bounds.mono (hp : Bounds x p u) (e : u ≤ v) : Bounds x p v := by
  intro h
  obtain ⟨z,hz,g⟩ := hp h
  exact ⟨z,hz,g.trans e⟩

lemma pay_bounds (hx : Positive x) (n : ℕ) (t : Term) (m k : ℕ) :
    Bounds x (pay n t m k) (n * t.eval x - m) := by
  intro h
  obtain ⟨ha,hb,hl⟩ := LogGrid.sound (a := t.num*n) (b := t.den*m) (k := k) h
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left (Nat.cast_pos.mp hb))
  obtain ⟨z, hz, he⟩ := t.represents hx
  let c : ℝ := ↑(t.num*n) / (↑(t.den*m) : ℝ)
  have hc : 0 < c := div_pos ha hb
  have s := Real.log_le_sub_one_of_pos (mul_pos hc (Real.exp_pos z))
  rw [Real.log_mul hc.ne' (Real.exp_pos z).ne', Real.log_exp] at s
  have l := mul_le_mul_of_nonneg_left ((add_le_add_left hl z).trans s) hm.le
  refine ⟨_,hz.times m,?_⟩
  have e : (m:ℝ) * (c * exp z) = n * t.eval x := by
    simp only [c,he,Nat.cast_mul, mul_div_mul_comm]
    field_simp
  simp only [balance,pay,Nat.cast_mul]
  linarith

lemma collect_bounds (hx : Positive x) (n : ℕ) (ts : List Term) (a : ℕ) :
    Bounds x (collect n ts a)
      (n * (ts.map (Term.eval x)).sum - (collect n ts a).weight) := by
  induction ts generalizing a with
  | nil =>
    simp only [collect, guard, empty, List.map_nil, List.sum_nil, mul_zero, Nat.cast_zero, sub_zero]
    exact Bounds.guard (fun _ => empty_bounds)
  | cons t ts ih =>
    rw [collect, List.map_cons, List.sum_cons]
    apply ((pay_bounds hx n t _ _).add (ih _)).mono
    simp only [Bill.add, pay, Nat.cast_add]
    exact le_of_eq (by ring)

theorem row_bounds (hx : Positive x) {p : Poly} (hp : p.eval x ≤ 1) (n a : ℕ) :
    Bounds x (row p n a) 0 := by
  unfold row
  apply Bounds.guard
  intro e
  apply (collect_bounds hx _ _ _).mono
  rw [beq_iff_eq.mp e, Poly.sum_terms, Term.eval_one, one_mul]
  exact sub_nonpos.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hp)

theorem Bounds.impossible (h : Bounds x p 0) (hw : p.wins) : False := by
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨hv,hb⟩,hc⟩,hs⟩ := hw
  obtain ⟨z,hz,he⟩ := h hv
  rw [hz.cancel hb hc, zero_add] at he
  exact (mul_pos (sub_pos.mpr (show (offset:ℝ) * p.weight < p.score by exact_mod_cast hs))
    (unit_pos roots)).not_ge he

end
end Bill
end Shannon.Laurent
