module

public import Shannon.LogTangent

@[expose] public section

/-!
# Nonnegative lower estimates

The symbols omitted from a signed product have weight zero. The `idle`
case records only nonnegativity and hence works also for omitted branches
of a binary or signed support.
-/

namespace Shannon.Flower.Wide
open Tangent (Price Bill)

inductive Quote where
  | idle
  | amount (v : Price)

namespace Quote

def ratio (m n : ℕ) := if m = 0 then idle else amount (Price.fixed m n)

instance (n : ℕ) : OfNat Quote n := ⟨ratio n 1⟩

def add : Quote → Quote → Quote
  | .idle, b => b
  | a, .idle => a
  | .amount a, .amount b => .amount (Price.add a b)

def mul : Quote → Quote → Quote
  | .amount a, .amount b => .amount (Price.mul a b)
  | _, _ => .idle

instance : Add Quote := ⟨add⟩
instance : Mul Quote := ⟨mul⟩

def power (a : Quote) : ℕ → Quote
  | 0 => 1
  | n+1 => power a n * a

instance : Pow Quote ℕ := ⟨power⟩

def pay (n : ℕ) : Quote → Bill
  | .idle => .zero
  | .amount p => .pay n p

def Valid (x : ℕ → ℝ) : Quote → ℝ → Prop
  | .idle, u => 0 ≤ u
  | .amount p, u => Price.Valid x p u

variable {x : ℕ → ℝ} {a b : Quote} {u v : ℝ}

lemma Valid.nonneg (h : Valid x a u) : 0 ≤ u := by
  cases a with
  | idle => exact h
  | amount p => exact (show Price.Valid x p u from h).1.le

lemma Valid.mono (h : Valid x a u) (hu : u ≤ v) : Valid x a v := by
  cases a with
  | idle => exact h.nonneg.trans hu
  | amount p => exact Price.Valid.mono (x := x) (a := p) h hu

lemma Valid.ratio {m n : ℕ} (hn : 0 < n) :
    Valid x (ratio m n) ((m:ℝ)/n) := by
  unfold Quote.ratio
  split
  · show 0 ≤ _
    positivity
  next h => exact Price.valid_fixed x (Nat.pos_of_ne_zero h) hn

lemma Valid.num (n : ℕ) : Valid x (Quote.ratio n 1) n := by
  simpa using Valid.ratio (x := x) (m := n) (show 0 < 1 from Nat.zero_lt_one)

lemma Valid.one : Valid x 1 1 := by
  change Valid x (Quote.ratio 1 1) 1
  simpa using Valid.num (x := x) 1

lemma Valid.mul (h : Valid x a u) (g : Valid x b v) : Valid x (a*b) (u*v) := by
  have w := mul_nonneg h.nonneg g.nonneg
  cases a <;> cases b
  · exact w
  · exact w
  · exact w
  · exact Price.Valid.mul h g

lemma Valid.add (h : Valid x a u) (g : Valid x b v) (hx : Tangent.Bounded x) :
    Valid x (a+b) (u+v) := by
  cases a with
  | idle => exact g.mono (le_add_of_nonneg_left h.nonneg)
  | amount a =>
    cases b with
    | idle => exact h.mono (le_add_of_nonneg_right g.nonneg)
    | amount b => exact Price.Valid.add hx h g

lemma Valid.pow (h : Valid x a u) (n : ℕ) : Valid x (a^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Valid.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Valid.pay (h : Valid x a u) (n : ℕ) (hu : u ≤ 1) :
    Bill.Sound x (a.pay n) := by
  cases a with
  | idle => exact Bill.sound_zero
  | amount p => exact Bill.sound_pay n h hu

end Quote
end Shannon.Flower.Wide
