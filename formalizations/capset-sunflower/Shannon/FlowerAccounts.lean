module

public import Shannon.FlowerLog
public import Shannon.Columns

@[expose] public section

/-!
# Exact accounting in a product comparison

A column represents an integer multiple of a log price. Packing each
column in one base-`radix` digit lets us add whole rows at once. The
positive and negative sides are separate. A bound on the largest digit
is propagated with every operation and checked when we read a total.

Local columns stand for intermediate results. We may erase these
columns only when all their charges and receipts match exactly.
-/

namespace Shannon.Flower.Stream

def width : ℕ := 72
def radix : ℕ := 2 ^ width
@[irreducible] def columns : ℕ := 8192

def item (i n : ℕ) : Columns := ⟨n <<< (width * i), 0, n⟩

private lemma value_item {x : ℕ → ℝ} {i : ℕ} (hi : i < columns) (n : ℕ) :
    Columns.Value radix columns x (item i n) (n * x i) := by
  simpa only [item, Nat.shiftLeft_eq, pow_mul, radix] using
    (Columns.value_item (radix := radix) (x := x) hi n)

/-- The local log values are assigned in order. Previously proved
inequalities have to hold for every completion of the current prefix. -/
structure Wallet where
  price : ℕ → ℝ
  count : ℕ
  saved : ℕ → ℝ

namespace Wallet

def Fits (x : Wallet) (y : ℕ → ℝ) := ∀ i < x.count, y i = x.saved i

def push (x : Wallet) (u : ℝ) : Wallet :=
  ⟨x.price, x.count + 1, fun i => if i = x.count then u else x.saved i⟩

variable {x : Wallet} {y : ℕ → ℝ} {u : ℝ}

lemma Fits.tail (h : (x.push u).Fits y) : x.Fits y :=
  fun i hi => (h i (Nat.lt_succ_of_lt hi)).trans (ite_eq_right hi.ne)

lemma Fits.head (h : (x.push u).Fits y) : y x.count = u :=
  (h _ (Nat.lt_succ_self _)).trans (ite_eq_left rfl)

end Wallet

structure Bill where
  main : Columns
  aux : Columns
  gain : ℕ
  loss : ℕ

namespace Bill

def zero : Bill := ⟨.zero, .zero, 0, 0⟩

def add (a b : Bill) : Bill :=
  ⟨a.main.add b.main, a.aux.add b.aux, a.gain + b.gain, a.loss + b.loss⟩

def constant (a b n : ℕ) : Bill :=
  let r := ratio a b
  ⟨.zero, .zero, n * r.gain, n * r.loss⟩

def key (i n : ℕ) (inverse : Bool) : Bill :=
  let z := item i n
  ⟨if inverse then z.neg else z, .zero, 0, 0⟩

def hold (i n : ℕ) : Bill := ⟨.zero, item i n, 0, 0⟩
def give (i n : ℕ) : Bill := ⟨.zero, (item i n).neg, 0, 0⟩

def close (a : Bill) : Bill :=
  if a.aux.bound < radix ∧ a.aux.credit = a.aux.debit then
    ⟨a.main, .zero, a.gain, a.loss⟩
  else zero

def Sound (x : Wallet) (a : Bill) (v : ℝ) :=
  ∀ y, x.Fits y → ∃ u w, Columns.Value radix columns x.price a.main u ∧
    Columns.Value radix columns y a.aux w ∧
    (a.gain : ℝ) - a.loss + precision * (u + w) ≤ precision * v

variable {x : Wallet} {a b : Bill} {u v : ℝ}

lemma sound_zero : Sound x zero 0 := by
  intro y _
  exact ⟨0, 0, Columns.value_zero, Columns.value_zero, by simp [zero]⟩

lemma Sound.add (h : Sound x a u) (k : Sound x b v) : Sound x (a.add b) (u + v) := by
  intro y e
  obtain ⟨p, q, hp, hq, h'⟩ := h y e
  obtain ⟨s, t, hs, ht, k'⟩ := k y e
  refine ⟨_, _, hp.add hs, hq.add ht, ?_⟩
  simp only [Bill.add, Nat.cast_add]
  linarith only [h', k']

lemma Sound.mono (h : Sound x a u) (e : u ≤ v) : Sound x a v := by
  intro y ey
  obtain ⟨p, q, hp, hq, h'⟩ := h y ey
  exact ⟨p, q, hp, hq, h'.trans (mul_le_mul_of_nonneg_left e precision_pos.le)⟩

lemma Sound.extend (h : Sound x a u) (v : ℝ) : Sound (x.push v) a u :=
  fun y e => h y e.tail

lemma sound_constant {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Sound x (constant a b n) (n * (Real.log a - Real.log b)) := by
  intro y _
  refine ⟨0, 0, Columns.value_zero, Columns.value_zero, ?_⟩
  simp only [constant, Nat.cast_mul, mul_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_left (ratio_le ha hb) (Nat.cast_nonneg (α := ℝ) n)]

lemma sound_key {i : ℕ} (hi : i < columns) (n : ℕ) :
    Sound x (key i n false) (n * x.price i) ∧ Sound x (key i n true) (-(n * x.price i)) := by
  constructor <;> intro y _
  · exact ⟨_, _, value_item hi n, Columns.value_zero, by simp [key]⟩
  · exact ⟨_, _, (value_item hi n).neg, Columns.value_zero, by simp [key]⟩

lemma sound_hold (h : x.count < columns) (u : ℝ) (n : ℕ) :
    Sound (x.push u) (hold x.count n) (n * u) := by
  intro y e
  exact ⟨_, _, Columns.value_zero, value_item h n, by simp [hold, e.head]⟩

lemma sound_give (h : x.count < columns) (u : ℝ) (n : ℕ) :
    Sound (x.push u) (give x.count n) (-(n * u)) := by
  intro y e
  exact ⟨_, _, Columns.value_zero, (value_item h n).neg, by simp [give, e.head]⟩

lemma Sound.close (h : Sound x a 0) (y : Wallet) (e : y.price = x.price) :
    Sound y a.close 0 := by
  unfold Bill.close
  split
  next k =>
    obtain ⟨p, q, hp, hq, h'⟩ := h x.saved (fun _ _ => rfl)
    rw [hq.cancel k.1 k.2] at h'
    intro z _
    rw [e]
    exact ⟨_, _, hp, Columns.value_zero, h'⟩
  · exact sound_zero

end Bill
end Shannon.Flower.Stream
