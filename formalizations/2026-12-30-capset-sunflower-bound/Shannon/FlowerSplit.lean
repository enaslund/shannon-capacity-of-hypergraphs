module

public import Shannon.FlowerAccounts

@[expose] public section

/-!
# Splitting a charge at a sum

If a sum is used with multiplicity `n`, give its summands integer
multiplicities `m,k` totalling `n`. Each summand receives a correction
for its share. The estimate is the weighted arithmetic–geometric
mean inequality, including the cases of zero shares. Products simply
pass on their multiplicity to both factors.
-/

namespace Shannon.Flower.Stream
open Real

private lemma part_le {u v : ℝ} {m n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) :
    m*(log u + (log n - log m) - log v) ≤ n*u/v - m := by
  by_cases e : m = 0
  · rw [e,Nat.cast_zero,zero_mul,sub_zero]
    positivity
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero e
  have hq : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := log_le_sub_one_of_pos (show 0 < (n:ℝ)*u/(m*v) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul hq.ne' hu.ne',
    log_mul hp.ne' hv.ne'] at h
  have f := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_assoc',show (m:ℝ)*((n:ℝ)*u)/(m*v) = n*u/v by field_simp] at f
  linarith only [f]

lemma split_le {u v : ℝ} {m k n : ℕ} (hu : 0 < u) (hv : 0 < v) (h : m+k = n) :
    m*log u + m*(log n-log m) + (k*log v + k*(log n-log k)) ≤ n*log (u+v) := by
  by_cases hn : n = 0
  · simp [hn,show m = 0 by omega,show k = 0 by omega]
  have hn' := Nat.pos_of_ne_zero hn
  have p := part_le (m := m) hu (add_pos hu hv) hn'
  have q := part_le (m := k) hv (add_pos hu hv) hn'
  have a : (n:ℝ)*u/(u+v) + n*v/(u+v) = n := by
    rw [← add_div,← mul_add,mul_div_cancel_right₀ _ (add_pos hu hv).ne']
  have b : (m:ℝ) + k = n := by exact_mod_cast h
  linarith only [p,q,a,b,congrArg (· * log (u+v)) b]

/-- The code holds successive split proportions in units of 10⁻¹². -/
def base : ℕ := 10^12
def take (n t : ℕ) := min n ((n*(t%(base+1)) + base/2)/base)

abbrev Charge := ℕ → ℕ → Bill × ℕ

namespace Charge

def Valid (x : Wallet) (p : Charge) (u : ℝ) : Prop :=
  0 < u ∧ ∀ n t, (p n t).1.Sound x (n*log u)

def atom (f : ℕ → Bill) : Charge := fun n t => (f n,t)

def times (p q : Charge) : Charge := fun n t =>
  let a := p n t
  let b := q n a.2
  (a.1.add b.1,b.2)

def correction (n m : ℕ) : Bill := if m = 0 then .zero else .constant n m m

def split (p q : Charge) : Charge := fun n t =>
  let m := take n t
  let k := n-m
  let a := p m (t/(base+1))
  let b := q k a.2
  ((a.1.add (correction n m)).add (b.1.add (correction n k)),b.2)

variable {x : Wallet} {p q : Charge} {u v : ℝ}

lemma Valid.mono (h : Valid x p u) (e : u ≤ v) : Valid x p v :=
  ⟨h.1.trans_le e,fun n t => (h.2 n t).mono
    (mul_le_mul_of_nonneg_left (log_le_log h.1 e) (Nat.cast_nonneg n))⟩

lemma Valid.extend (h : Valid x p u) (r : ℝ) : Valid (x.push r) p u :=
  ⟨h.1,fun n t => (h.2 n t).extend r⟩

lemma Valid.times (h : Valid x p u) (e : Valid x q v) : Valid x (times p q) (u*v) := by
  refine ⟨mul_pos h.1 e.1,?_⟩
  intro n t
  rw [log_mul h.1.ne' e.1.ne',mul_add]
  exact (h.2 n t).add (e.2 n (p n t).2)

lemma correction_ok {n m : ℕ} (h : m ≤ n) :
    (correction n m).Sound x (m*(log n-log m)) := by
  unfold correction
  split
  next e => rw [e,Nat.cast_zero,zero_mul]; exact Bill.sound_zero
  next e => exact Bill.sound_constant (lt_of_lt_of_le (Nat.pos_of_ne_zero e) h)
              (Nat.pos_of_ne_zero e) m

lemma Valid.split (h : Valid x p u) (e : Valid x q v) : Valid x (split p q) (u+v) := by
  refine ⟨add_pos h.1 e.1,?_⟩
  intro n t
  have hm : take n t ≤ n := min_le_left _ _
  have hk : n-take n t ≤ n := Nat.sub_le _ _
  exact (( (h.2 _ (t/(base+1))).add (correction_ok hm)).add
    ((e.2 _ (p (take n t) (t/(base+1))).2).add (correction_ok hk))).mono
    (split_le h.1 e.1 (Nat.add_sub_of_le hm))

end Charge
end Shannon.Flower.Stream
