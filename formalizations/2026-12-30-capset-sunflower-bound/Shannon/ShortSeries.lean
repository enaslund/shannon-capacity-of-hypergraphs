module

public import Shannon.ShortPolynomial

@[expose] public section

/-!
# Evaluating the point polynomial

A binomial average halves the parameter of a probability of zero
or one successes. Three such functions span the initial data.
Their iterates give a short formula for every coefficient.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

lemma bin.sub (n : ℕ) (f g : ℕ → ℝ) : bin n (fun i => f i - g i) = bin n f - bin n g := by
  simp only [sub_eq_add_neg,← neg_one_mul (g _)]
  rw [bin.add,bin.mul,neg_one_mul]

namespace Short

def none (t : ℝ) (n : ℕ) := (1-t)^n
def once (t : ℝ) (n : ℕ) := n*t*(1-t)^(n-1)
def base (t : ℝ) (n : ℕ) := 8/25 * none (t/2) n + 7/25 * none t n + 1/25 * once t n
def increment (t : ℝ) (n : ℕ) := 1/2 * base (t/2) n - base t n + 3/10 * none t n

def more (b : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | d+1 => fun t n => increment t n + (b/2)*more b d (t/2) n

def series (b : ℝ) (d : ℕ) (t : ℝ) (n : ℕ) := base t n + b*more b d t n

lemma none_step (t : ℝ) (n : ℕ) : none t (n+1) = (1-t)*none t n := pow_succ' _ _

lemma once_step (t : ℝ) (n : ℕ) :
    once t (n+1) = (1-t)*once t n + t*none t n := by
  cases n
  · simp [once,none]
  · simp only [once,none,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

@[simp] lemma bin_none (t : ℝ) (n : ℕ) : bin n (none t) = none (t/2) n := by
  induction n with
  | zero => simp [none,bin]
  | succ n ih =>
    rw [bin,ih,none_step (t/2)]
    simp_rw [none_step,bin.mul,ih]
    ring

@[simp] lemma bin_once (t : ℝ) (n : ℕ) : bin n (once t) = once (t/2) n := by
  induction n with
  | zero => simp [once,bin]
  | succ n ih =>
    rw [bin,ih,once_step (t/2)]
    simp_rw [once_step,bin.add,bin.mul,ih,bin_none]
    ring

@[simp] lemma bin_base (t : ℝ) (n : ℕ) : bin n (base t) = base (t/2) n := by
  change bin n (fun i => 8/25 * none (t/2) i + 7/25 * none t i + 1/25 * once t i) = _
  rw [bin.add,bin.add,bin.mul,bin.mul,bin.mul,bin_none,bin_none,bin_once]
  rfl

@[simp] lemma bin_increment (t : ℝ) (n : ℕ) : bin n (increment t) = increment (t/2) n := by
  change bin n (fun i => 1/2 * base (t/2) i - base t i + 3/10 * none t i) = _
  rw [bin.add,bin.sub,bin.mul,bin.mul,bin_base,bin_base,bin_none]
  rfl

@[simp] lemma bin_more (b : ℝ) (d : ℕ) (t : ℝ) (n : ℕ) :
    bin n (more b d t) = more b d (t/2) n := by
  induction d generalizing t with
  | zero => simp [more]
  | succ d ih =>
    rw [more]
    dsimp only
    rw [bin.add,bin.mul,bin_increment,ih]

@[simp] lemma bin_series (b : ℝ) (d : ℕ) (t : ℝ) (n : ℕ) :
    bin n (series b d t) = series b d (t/2) n := by
  change bin n (fun i => base t i + b*more b d t i) = _
  rw [bin.add,bin.mul,bin_base,bin_more]
  rfl

lemma base_one : base 1 = seed := by
  funext n
  match n with
  | 0 | 1 => norm_num [base,none,once,seed]
  | n+2 =>
    simp only [base,none,once,seed,sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero,
      add_zero,Nat.succ_sub_one]
    rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div_pow,div_eq_mul_one_div (8/25:ℝ)]

lemma debit_eq (n : ℕ) : debit n = seed n - 3/10 * none 1 n := by
  cases n <;> simp [debit,seed,none]
  norm_num

lemma increment_pos (d n : ℕ) : 0 ≤ increment (1/2^d) n := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero,div_one,increment,← bin_base,base_one]
    have h := initial n
    rw [debit_eq] at h
    linarith only [h]
  | succ d ih =>
    rw [pow_succ,div_mul_eq_div_div,← bin_increment]
    exact (bin.const _ 0).symm.le.trans (bin.mono _ fun i _ => ih i)

lemma base_pos (d n : ℕ) : 0 < base (1/2^d) n := by
  induction d generalizing n with
  | zero => rw [pow_zero,div_one,base_one]; exact seed_pos n
  | succ d ih =>
    rw [pow_succ,div_mul_eq_div_div,← bin_base]
    refine lt_of_lt_of_le ?_ (bin.lower n (fun i => (ih i).le))
    have := ih 0
    have := ih 1
    positivity

lemma series_one (b : ℝ) (d : ℕ) : series b d 1 = gain b d := by
  induction d with
  | zero => funext n; simp [series,more,base_one,gain]
  | succ d ih =>
    funext n
    rw [gain]
    dsimp only
    rw [← ih,bin_series,debit_eq]
    unfold series
    rw [more]
    dsimp only
    rw [increment,base_one]
    ring

lemma mean_entry (q b : ℝ) (d n : ℕ) :
    bin n (entry q b d) = q + budget q * series b d (1/4) n := by
  have e (k : ℕ) : entry q b d k = q + budget q * series b d (1/2) k := by
    unfold entry point
    rw [bin.add _ (fun _ => q),bin.mul,bin.const,← series_one,bin_series]
  rw [show entry q b d = _ from funext e,bin.add,bin.mul,bin.const,bin_series]
  norm_num

end Short
end Shannon.Layer.Active
