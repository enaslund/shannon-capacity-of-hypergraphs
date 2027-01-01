module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Integer arithmetic for linear forms

Both certificates add many inequalities in log prices. Each coefficient
is a difference of two natural numbers. Pack all the positive parts
into one integer and all the negative parts into another, in a common
base. Adding the integers adds the forms.

The coefficients may exceed the base during a computation. We carry a
bound on their size and check it before reading off the digits.
`Value.cancel` treats exact cancellation. For the final inequality
`Value.residue_bound` bounds the effect of every remaining coefficient.
-/

namespace Shannon

structure Columns where
  credit : ℕ
  debit : ℕ
  bound : ℕ

namespace Columns

def zero : Columns := ⟨0, 0, 0⟩
def add (p q : Columns) : Columns := ⟨p.credit + q.credit, p.debit + q.debit, p.bound + q.bound⟩
def neg (p : Columns) : Columns := ⟨p.debit, p.credit, p.bound⟩

def times (n : ℕ) (a : Columns) : Columns := ⟨n * a.credit, n * a.debit, n * a.bound⟩

abbrev Digits := ℕ → ℕ

def pack (radix n : ℕ) (f : Digits) := ∑ i ∈ Finset.range n, f i * radix ^ i

variable {radix slots : ℕ}

theorem pack_step (n : ℕ) (f : Digits) :
    pack radix (n + 1) f = f 0 + radix * pack radix n (fun i => f (i + 1)) := by
  simp only [pack, Finset.sum_range_succ', Finset.mul_sum, pow_succ, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem digit {f : Digits} (n : ℕ) (h : f 0 < radix) :
    pack radix (n + 1) f % radix = f 0 ∧ pack radix (n + 1) f / radix =
      pack radix n (fun i => f (i + 1)) := by
  rw [pack_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt h, zero_add]
  exact ⟨rfl, rfl⟩

theorem pack_add (a b : Digits) :
    pack radix slots a + pack radix slots b = pack radix slots (fun i => a i + b i) := by
  simp only [pack, add_mul, Finset.sum_add_distrib]

theorem pack_times (n : ℕ) (a : Digits) :
    n * pack radix slots a = pack radix slots (fun i => n * a i) := by
  simp only [pack, mul_assoc, Finset.mul_sum]

lemma injective {n : ℕ} {f g : ℕ → ℕ} (h : pack radix n f = pack radix n g)
    (e : ∀ i < n, f i < radix ∧ g i < radix) : ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    obtain ⟨ha, hb⟩ := e 0 (by omega)
    have d := digit n ha
    rw [h] at d
    intro i hi
    cases i with
    | zero => exact d.1.symm.trans (digit n hb).1
    | succ i =>
      exact ih (d.2.symm.trans (digit n hb).2) (fun j hj => e (j + 1) (by omega)) i (by omega)

def residueN (radix : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (a % radix - b % radix) + (b % radix - a % radix) +
    residueN radix n (a / radix) (b / radix)

def residue (radix slots : ℕ) (p : Columns) := residueN radix slots p.credit p.debit

private theorem residue_sum (n : ℕ) (f g : Digits)
    (hf : ∀ i < n, f i < radix) (hg : ∀ i < n, g i < radix) :
    residueN radix n (pack radix n f) (pack radix n g) =
      ∑ i ∈ Finset.range n, ((f i - g i) + (g i - f i)) := by
  induction n generalizing f g with
  | zero => simp [residueN]
  | succ n ih =>
    have d := digit n (hf 0 (by omega))
    have e := digit n (hg 0 (by omega))
    rw [residueN, d.1, d.2, e.1, e.2, ih _ _ (fun i hi => hf (i + 1) (by omega))
      (fun i hi => hg (i + 1) (by omega)), Finset.sum_range_succ', add_comm]

noncomputable section

def dot (x : ℕ → ℝ) (f g : Digits) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ((f i : ℝ) - g i) * x i

/-- The coordinates of the two integers realize the given linear form.
The bound is kept separately so we can still reason about a sum before
we have checked the size of its digits. -/
def Value (radix slots : ℕ) (x : ℕ → ℝ) (p : Columns) (v : ℝ) : Prop :=
  ∃ f g : Digits, p.credit = pack radix slots f ∧ p.debit = pack radix slots g ∧
    (∀ i < slots, f i ≤ p.bound ∧ g i ≤ p.bound) ∧ v = dot x f g slots

variable {x : ℕ → ℝ} {p q : Columns} {v w : ℝ}

lemma value_zero : Value radix slots x zero 0 := by
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp [zero, pack, dot]

lemma value_item {i : ℕ} (hi : i < slots) (n : ℕ) :
    Value radix slots x ⟨n * radix ^ i, 0, n⟩ (n * x i) := by
  refine ⟨fun j => if j = i then n else 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · simp [pack, hi, ite_mul]
  · simp [pack]
  · intro j _
    dsimp only
    split <;> simp
  · simp [dot, ite_mul, hi]

lemma Value.neg (h : Value radix slots x p v) : Value radix slots x p.neg (-v) := by
  obtain ⟨f, g, hf, hg, b, rfl⟩ := h
  refine ⟨g, f, hg, hf, fun i hi => (b i hi).symm, ?_⟩
  simp only [dot, ← Finset.sum_neg_distrib, ← neg_mul, neg_sub]

lemma Value.add (hp : Value radix slots x p v) (hq : Value radix slots x q w) :
    Value radix slots x (p.add q) (v + w) := by
  obtain ⟨f, g, hf, hg, h, rfl⟩ := hp
  obtain ⟨a, b, ha, hb, k, rfl⟩ := hq
  refine ⟨fun i => f i + a i, fun i => g i + b i, ?_, ?_, ?_, ?_⟩
  · simp only [Columns.add, hf, ha, pack_add]
  · simp only [Columns.add, hg, hb, pack_add]
  · intro i hi
    exact ⟨Nat.add_le_add (h i hi).1 (k i hi).1, Nat.add_le_add (h i hi).2 (k i hi).2⟩
  · rw [dot, dot, dot, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    push_cast
    ring

lemma Value.times (hp : Value radix slots x p v) (n : ℕ) :
    Value radix slots x (times n p) (n * v) := by
  obtain ⟨f, g, hf, hg, h, rfl⟩ := hp
  refine ⟨fun i => n * f i, fun i => n * g i, ?_, ?_, ?_, ?_⟩
  · simp only [Columns.times, hf, pack_times]
  · simp only [Columns.times, hg, pack_times]
  · intro i hi
    exact ⟨Nat.mul_le_mul_left _ (h i hi).1, Nat.mul_le_mul_left _ (h i hi).2⟩
  · rw [dot, dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    push_cast
    ring

lemma Value.cancel (h : Value radix slots x p v)
  (hp : p.bound < radix) (e : p.credit = p.debit) : v = 0 := by
  obtain ⟨f, g, hf, hg, b, rfl⟩ := h
  have t := injective (hf.symm.trans (e.trans hg)) (fun i hi =>
    ⟨(b i hi).1.trans_lt hp, (b i hi).2.trans_lt hp⟩)
  apply Finset.sum_eq_zero
  intro i hi
  rw [t i (Finset.mem_range.mp hi), sub_self, zero_mul]

lemma Value.residue_bound {radius : ℕ} (hp : Value radix slots x p v)
    (hx : ∀ i, |x i| ≤ (radius : ℝ)) (h : p.bound < radix) :
    -((radius : ℝ) * residue radix slots p) ≤ v := by
  obtain ⟨f, g, hf, hg, e, rfl⟩ := hp
  rw [residue, hf, hg, residue_sum _ _ _ (fun i hi => (e i hi).1.trans_lt h)
    (fun i hi => (e i hi).2.trans_lt h), Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, dot]
  apply Finset.sum_le_sum
  intro i _
  have k (a b : ℕ) : |(a : ℝ) - b| ≤ (↑(a - b) : ℝ) + ↑(b - a) := by
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  have m := (abs_mul _ (x i)).trans_le (mul_le_mul (k (f i) (g i)) (hx i) (abs_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [Nat.cast_add, mul_comm]
  exact (abs_le.mp m).1

end
end Columns
end Shannon
