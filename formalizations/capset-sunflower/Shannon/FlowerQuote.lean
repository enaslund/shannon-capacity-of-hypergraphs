module

public import Shannon.FlowerAccounts

@[expose] public section

/-!
# Charging a sum with a nonnegative lower estimate

If a sum is used with multiplicity `n`, give its summands integer
multiplicities `m,k` summing to `n`. Each summand receives a correction
for its share. The estimate is the weighted arithmetic–geometric
mean inequality, including the cases of zero shares. Products simply
pass on their multiplicity to both factors.
-/

namespace Shannon.Flower.Stream
open Real

private lemma part_le {u v : ℝ} {m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) :
    m * (log u + (log n - log m) - log v) ≤ n * u / v - m := by
  by_cases e : m = 0
  · rw [e, Nat.cast_zero, zero_mul, sub_zero]
    positivity
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  have hq : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := log_le_sub_one_of_pos (show 0 < (n : ℝ) * u / (m * v) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hq.ne' hu.ne',
    log_mul hp.ne' hv.ne'] at h
  have f := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_div_assoc', show (m : ℝ) * ((n : ℝ) * u) / (m * v) = n * u / v
    by field_simp] at f
  linarith only [f]

lemma split_le {u v : ℝ} {m k n : ℕ} (hu : 0 < u) (hv : 0 < v) (h : m + k = n) :
    m * log u + m * (log n - log m) + (k * log v + k * (log n - log k)) ≤ n * log (u + v) := by
  by_cases hn : n = 0
  · simp [hn, show m = 0 by omega, show k = 0 by omega]
  have hn' := Nat.pos_of_ne_zero hn
  have p := part_le (m := m) hu (add_pos hu hv) hn'
  have q := part_le (m := k) hv (add_pos hu hv) hn'
  have a : (n : ℝ) * u / (u + v) + n * v / (u + v) = n := by
    rw [← add_div, ← mul_add, mul_div_cancel_right₀ _ (add_pos hu hv).ne']
  have b : (m : ℝ) + k = n := by exact_mod_cast h
  linarith only [p, q, a, b, congrArg (· * log (u + v)) b]

/-- Approximate values let us split a charge in proportion to the two
summands. Any estimates work since we check the resulting integer sum. -/
def scale : ℕ := 2 ^ 80

structure Charge where
  value : ℕ
  pay : ℕ → Bill

namespace Charge

def Valid (x : Wallet) (p : Charge) (u : ℝ) : Prop :=
  0 < u ∧ ∀ n, (p.pay n).Sound x (n * log u)

def times (p q : Charge) : Charge :=
  ⟨p.value * q.value / scale, fun n => (p.pay n).add (q.pay n)⟩

/-- Charge one summand, including its correction `m log(n/m)`. -/
def charge (p : Charge) (n m : ℕ) : Bill :=
  if m = 0 then .zero else
    let a := p.pay m
    let r := ratio n m
    { a with gain := a.gain + m * r.gain, loss := a.loss + m * r.loss }

def share (p q : Charge) (n : ℕ) :=
  min n ((n * p.value + (p.value + q.value) / 2) / (p.value + q.value))

def split (p q : Charge) : Charge :=
  ⟨p.value + q.value, fun n =>
    let m := p.share q n
    let k := n - m
    (p.charge n m).add (q.charge n k)⟩

variable {x : Wallet} {p q : Charge} {u v : ℝ}

lemma Valid.mono (h : Valid x p u) (e : u ≤ v) : Valid x p v :=
  ⟨h.1.trans_le e, fun n => (h.2 n).mono
    (mul_le_mul_of_nonneg_left (log_le_log h.1 e) (Nat.cast_nonneg n))⟩

lemma Valid.extend (h : Valid x p u) (r : ℝ) : Valid (x.push r) p u :=
  ⟨h.1, fun n => (h.2 n).extend r⟩

lemma Valid.times (h : Valid x p u) (e : Valid x q v) : Valid x (times p q) (u * v) := by
  refine ⟨mul_pos h.1 e.1, ?_⟩
  intro n
  rw [log_mul h.1.ne' e.1.ne', mul_add]
  exact (h.2 n).add (e.2 n)

lemma Valid.charge (h : Valid x p u) {n m : ℕ} (le : m ≤ n) :
    (p.charge n m).Sound x (m * log u + m * (log n - log m)) := by
  unfold Charge.charge
  split
  next e => simp only [e, Nat.cast_zero, zero_mul, add_zero]; exact Bill.sound_zero
  next e =>
    have pos := Nat.pos_of_ne_zero e
    exact (h.2 m).add (Bill.sound_constant (pos.trans_le le) pos m)

lemma Valid.split (h : Valid x p u) (e : Valid x q v) : Valid x (split p q) (u + v) := by
  refine ⟨add_pos h.1 e.1, ?_⟩
  intro n
  have hm : p.share q n ≤ n := min_le_left _ _
  have hk : n - p.share q n ≤ n := Nat.sub_le _ _
  exact ((h.charge hm).add (e.charge hk)).mono
    (split_le h.1 e.1 (Nat.add_sub_of_le hm))

end Charge
end Shannon.Flower.Stream

/-!
## Nonnegative lower estimates

An omitted branch contributes only nonnegativity. A positive estimate
can be used with any integer multiplicity. A saved estimate has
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
  if m = n then amount ⟨scale, fun _ => .zero⟩
  else amount ⟨scale * m / n, Bill.constant m n⟩

instance (n : ℕ) : OfNat Quote n := ⟨ratio n 1⟩

def key (r i : ℕ) (inverse : Bool) : Quote :=
  if i < columns then amount
    ⟨if inverse then scale ^ 2 / r else r, fun n => .key i n inverse⟩ else idle

def add : Quote → Quote → Quote
  | .idle, b => b
  | a, .idle => a
  | .amount a, .amount b => .amount (a.split b)

def mul : Quote → Quote → Quote
  | .amount a, .amount b => .amount (a.times b)
  | _, _ => .idle

instance : Add Quote := ⟨add⟩
instance : Mul Quote := ⟨mul⟩

def pay (n : ℕ) : Quote → Bill
  | .idle => .zero
  | .amount p => p.pay n

def save (i : ℕ) : Quote → Quote
  | .idle => .idle
  | .amount p => if i < columns then .amount ⟨p.value, Bill.hold i⟩ else .idle

def receipt (i n : ℕ) : Quote → Bill
  | .idle => .zero
  | .amount p => if i < columns then (p.pay n).add (.give i n) else .zero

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
    Valid x (ratio m n) ((m : ℝ) / n) := by
  unfold Quote.ratio
  split
  · show 0 ≤ _
    positivity
  next h =>
    have hm := Nat.pos_of_ne_zero h
    split
    next e =>
      rw [e, div_self (by positivity)]
      refine ⟨zero_lt_one, ?_⟩
      intro n
      rw [Real.log_one, mul_zero]
      exact Bill.sound_zero
    · refine ⟨by positivity, ?_⟩
      intro k
      rw [Real.log_div (by positivity) (by positivity)]
      exact Bill.sound_constant hm hn k

lemma Valid.num (n : ℕ) : Valid x (Quote.ratio n 1) n := by
  simpa using Valid.ratio (x := x) (m := n) (show 0 < 1 from Nat.zero_lt_one)

lemma Valid.one : Valid x 1 1 := by
  change Valid x (Quote.ratio 1 1) 1
  simpa using Valid.num (x := x) 1

lemma valid_key (r : ℕ) {i : ℕ} (hu : 0 < u) (e : x.price i = Real.log u) :
    Valid x (key r i false) u ∧ Valid x (key r i true) u⁻¹ := by
  unfold key
  split
  next h =>
    rw [Valid, Valid]
    refine ⟨⟨hu, fun n => ?_⟩, inv_pos.mpr hu, fun n => ?_⟩
    · rw [← e]
      exact (Bill.sound_key h n).1
    · rw [Real.log_inv, ← e, mul_neg]
      exact (Bill.sound_key h n).2
  · exact ⟨hu.le, (inv_pos.mpr hu).le⟩

lemma Valid.mul (h : Valid x a u) (g : Valid x b v) : Valid x (a * b) (u * v) := by
  have w := mul_nonneg h.nonneg g.nonneg
  cases a <;> cases b
  · exact w
  · exact w
  · exact w
  · exact Charge.Valid.times h g

lemma Valid.add (h : Valid x a u) (g : Valid x b v) : Valid x (a + b) (u + v) := by
  cases a with
  | idle => exact g.mono (le_add_of_nonneg_left h.nonneg)
  | amount a =>
    cases b with
    | idle => exact h.mono (le_add_of_nonneg_right g.nonneg)
    | amount b => exact Charge.Valid.split h g

lemma Valid.pay (h : Valid x a u) (n : ℕ) (hu : u ≤ 1) :
    (a.pay n).Sound x 0 := by
  cases a with
  | idle => exact Bill.sound_zero
  | amount p =>
    rw [Valid] at h
    exact (h.2 n).mono
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (Real.log_nonpos h.1.le hu))

lemma Valid.save (h : Valid x a u) :
    Valid (x.push (Real.log u)) (a.save x.count) u ∧
    ∀ n, (a.receipt x.count n).Sound (x.push (Real.log u)) 0 := by
  cases a with
  | idle => exact ⟨h, fun _ => Bill.sound_zero⟩
  | amount p =>
    rw [Valid] at h
    simp only [Quote.save, receipt]
    split
    next e =>
      refine ⟨⟨h.1, fun k => Bill.sound_hold e _ k⟩, ?_⟩
      intro n
      exact (((h.2 n).extend _).add (Bill.sound_give e _ n)).mono (add_neg_cancel _).le
    · exact ⟨h.1.le, fun _ => Bill.sound_zero⟩

end Quote
end Shannon.Flower.Wide
