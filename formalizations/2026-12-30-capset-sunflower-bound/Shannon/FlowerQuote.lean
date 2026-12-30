module

public import Shannon.FlowerSplit

@[expose] public section

/-!
# Nonnegative lower estimates

An omitted branch contributes only nonnegativity. A positive estimate
can be used with any integer multiplicity. A saved estimate also has
a local column, so that later computations can refer to its value.
-/

namespace Shannon.Flower.Wide
open Shannon.Flower.Stream

inductive Quote where
  | idle
  | amount (p : Charge)

namespace Quote

def ratio (m n : ℕ) : Quote :=
  if m = 0 then idle else
  if m = n then amount (Charge.atom fun _ => .zero)
  else amount (Charge.atom (Bill.constant m n))

instance (n : ℕ) : OfNat Quote n := ⟨ratio n 1⟩

def key (i : ℕ) (inverse : Bool) : Quote :=
  if i < columns then amount (Charge.atom fun n => .key i n inverse) else idle

def add : Quote → Quote → Quote
  | .idle, b => b
  | a, .idle => a
  | .amount a, .amount b => .amount (a.split b)

def mul : Quote → Quote → Quote
  | .amount a, .amount b => .amount (a.times b)
  | _, _ => .idle

instance : Add Quote := ⟨add⟩
instance : Mul Quote := ⟨mul⟩

def power (a : Quote) : ℕ → Quote
  | 0 => 1
  | n+1 => power a n * a

instance : Pow Quote ℕ := ⟨power⟩

def pay (n t : ℕ) : Quote → Bill
  | .idle => .zero
  | .amount p => (p n t).1

def save (i : ℕ) : Quote → Quote
  | .idle => .idle
  | .amount _ => if i < columns then .amount (Charge.atom (Bill.hold i)) else .idle

def receipt (i n t : ℕ) : Quote → Bill
  | .idle => .zero
  | .amount p => if i < columns then (p n t).1.add (.give i n) else .zero

def Valid (x : Wallet) : Quote → ℝ → Prop
  | .idle, u => 0 ≤ u
  | .amount p, u => p.Valid x u

variable {x : Wallet} {a b : Quote} {u v : ℝ}

lemma Valid.nonneg (h : Valid x a u) : 0 ≤ u := by
  cases a with
  | idle => exact h
  | amount p => exact (show p.Valid x u from h).1.le

lemma Valid.mono (h : Valid x a u) (hu : u ≤ v) : Valid x a v := by
  cases a with
  | idle => exact h.nonneg.trans hu
  | amount p => exact Charge.Valid.mono h hu

lemma Valid.extend (h : Valid x a u) (r : ℝ) : Valid (x.push r) a u := by
  cases a with
  | idle => exact h
  | amount p => exact Charge.Valid.extend h r

lemma Valid.ratio {m n : ℕ} (hn : 0 < n) :
    Valid x (ratio m n) ((m:ℝ)/n) := by
  unfold Quote.ratio
  split
  · show 0 ≤ _
    positivity
  next h =>
    have hm := Nat.pos_of_ne_zero h
    split
    next e =>
      rw [e,div_self (by positivity)]
      refine ⟨zero_lt_one,?_⟩
      intro n t
      rw [Real.log_one,mul_zero]
      exact Bill.sound_zero
    · refine ⟨by positivity,?_⟩
      intro k t
      rw [Real.log_div (by positivity) (by positivity)]
      exact Bill.sound_constant hm hn k

lemma Valid.num (n : ℕ) : Valid x (Quote.ratio n 1) n := by
  simpa using Valid.ratio (x := x) (m := n) (show 0 < 1 from Nat.zero_lt_one)

lemma Valid.one : Valid x 1 1 := by
  change Valid x (Quote.ratio 1 1) 1
  simpa using Valid.num (x := x) 1

lemma valid_key {i : ℕ} (hu : 0 < u) (e : x.price i = Real.log u) :
    Valid x (key i false) u ∧ Valid x (key i true) u⁻¹ := by
  unfold key
  split
  next h =>
    rw [Valid,Valid]
    refine ⟨⟨hu,fun n _ => ?_⟩,inv_pos.mpr hu,fun n _ => ?_⟩
    · rw [← e]
      exact (Bill.sound_key h n).1
    · rw [Real.log_inv,← e,mul_neg]
      exact (Bill.sound_key h n).2
  · exact ⟨hu.le,(inv_pos.mpr hu).le⟩

lemma Valid.mul (h : Valid x a u) (g : Valid x b v) : Valid x (a*b) (u*v) := by
  have w := mul_nonneg h.nonneg g.nonneg
  cases a <;> cases b
  · exact w
  · exact w
  · exact w
  · exact Charge.Valid.times h g

lemma Valid.add (h : Valid x a u) (g : Valid x b v) : Valid x (a+b) (u+v) := by
  cases a with
  | idle => exact g.mono (le_add_of_nonneg_left h.nonneg)
  | amount a =>
    cases b with
    | idle => exact h.mono (le_add_of_nonneg_right g.nonneg)
    | amount b => exact Charge.Valid.split h g

lemma Valid.pow (h : Valid x a u) (n : ℕ) : Valid x (a^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Valid.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Valid.pay (h : Valid x a u) (n t : ℕ) (hu : u ≤ 1) :
    (a.pay n t).Sound x 0 := by
  cases a with
  | idle => exact Bill.sound_zero
  | amount p =>
    rw [Valid] at h
    exact (h.2 n t).mono
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (Real.log_nonpos h.1.le hu))

lemma Valid.save (h : Valid x a u) (n t : ℕ) :
    Valid (x.push (Real.log u)) (a.save x.count) u ∧
    (a.receipt x.count n t).Sound (x.push (Real.log u)) 0 := by
  cases a with
  | idle => exact ⟨h,Bill.sound_zero⟩
  | amount p =>
    rw [Valid] at h
    simp only [Quote.save,receipt]
    split
    next e =>
      refine ⟨⟨h.1,fun k _ => Bill.sound_hold e _ k⟩,?_⟩
      exact (((h.2 n t).extend _).add (Bill.sound_give e _ n)).mono (add_neg_cancel _).le
    · exact ⟨h.1.le,Bill.sound_zero⟩

end Quote
end Shannon.Flower.Wide
