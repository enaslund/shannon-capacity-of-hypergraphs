module

public import Shannon.ReverseVault

@[expose] public section

/-!
# Integer accounting for a product proof

Every intermediate form has a reference price and up to ten
coefficients. We can collect all uses of one coefficient before
evaluating its defining arithmetic. Packed integer digits store these totals
while the calculation is traversed in reverse.

The even positions of a real vector hold log displacements at the
original inputs. The odd positions are temporary, one for each
coefficient of each stored form.
-/

namespace Shannon.Reverse

open Tangent

inductive Trie (α : Type)
  | nil
  | leaf (v : α)
  | fork (l r : Trie α)

namespace Trie

variable {α : Type}

def left : Trie α → Trie α
  | fork u _ => u
  | _ => nil

def right : Trie α → Trie α
  | fork _ v => v
  | _ => nil

def item (t : Trie α) (a : α) : α :=
  match t with
  | leaf b => b
  | _ => a

def read (a : α) (t : Trie α) (i : ℕ) : ℕ → α
  | 0 => t.item a
  | n+1 => if i%2 = 0 then t.left.read a (i/2) n else t.right.read a (i/2) n

def modify (a : α) (t : Trie α) (i : ℕ) (f : α → α) : ℕ → Trie α
  | 0 => leaf (f (t.item a))
  | n+1 =>
    if i%2 = 0 then fork (t.left.modify a (i/2) f n) t.right
    else fork t.left (t.right.modify a (i/2) f n)

lemma read_nil (a : α) (i n : ℕ) : nil.read a i n = a := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [read,left,right,ih,ite_self]

lemma read_modify (a : α) (t : Trie α) (i : ℕ) (f : α → α) (n : ℕ) :
    (t.modify a i f n).read a i n = f (t.read a i n) := by
  induction n generalizing i t with
  | zero => rfl
  | succ n ih =>
    by_cases h : i % 2 = 0 <;> simp [read,modify,h,left,right,ih]

lemma read_other (a : α) (t : Trie α) (f : α → α) {i j n : ℕ}
    (hi : i < 2^n) (hj : j < 2^n) (hne : i ≠ j) :
    (t.modify a i f n).read a j n = t.read a j n := by
  induction n generalizing i j t with
  | zero => simp only [pow_zero] at hi hj; omega
  | succ n ih =>
    rw [pow_succ] at hi hj
    by_cases h : i % 2 = 0 <;> by_cases k : j % 2 = 0 <;>
      simp only [read,modify,h,k,ite_true,ite_false,left,right]
    all_goals exact ih _ (by omega) (by omega) (by omega)

end Trie

def Bounded (y : ℕ → ℝ) := ∀ i, |y (2*i)| ≤ (radius : ℝ)

def Agrees (y z : ℕ → ℝ) := ∀ i, z (2*i) = y (2*i)

noncomputable def row (y : ℕ → ℝ) (i k : ℕ) := y (2*(16*i+k)+1)

/-- Replace the valuations of the sixteen possible coefficients of row i. -/
noncomputable def update (y : ℕ → ℝ) (i : ℕ) (r : ℕ → ℝ) (k : ℕ) :=
  if k%2 = 1 ∧ k/32 = i then r (k/2%16) else y k

lemma update_agrees (y i r) : Agrees y (update y i r) := by
  intro k
  exact ite_eq_right (by omega)

lemma update_same (y i r) (k : ℕ) (hk : k < 16) :
    row (update y i r) i k = r k := by
  unfold row update
  rw [ite_eq_left (by omega)]
  congr 1
  omega

lemma update_other (y i r) {j : ℕ} (h : j ≠ i) (k : ℕ) (hk : k < 16) :
    row (update y i r) j k = row y j k := by
  exact ite_eq_right (by omega)

abbrev Demand := ℕ → ℕ

def due (d : Demand) (k : ℕ) := d k

noncomputable def total (d : Demand) (x : ℕ → ℝ) :=
  ∑ k ∈ Finset.range 16, (due d k:ℝ)*x k

/-- Only one summand changes when a single input is charged. -/
lemma adjust_sum {i n : ℕ} (hi : i < n) (f g : ℕ → ℝ) (u : ℝ)
    (hu : g i = f i + u) (e : ∀ j ≠ i, g j = f j) :
    ∑ j ∈ Finset.range n, g j = (∑ j ∈ Finset.range n, f j) + u := by
  have h : (∑ j ∈ Finset.range n, if i = j then u else 0) = u := by simp [hi]
  rw [← h,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases k : i = j
  · subst j; simp [hu]
  · simp [k,e j (Ne.symm k)]

/-- A ledger records signed coefficients at inputs, nonnegative uses
of intermediate forms, and the constant part of the inequality. -/
structure Ledger where
  pos : Column (2^12)
  neg : Column (2^12)
  pending : Vault
  credit : ℕ
  debit : ℕ

namespace Ledger

def zero : Ledger := ⟨.zero,.zero,.zero,0,0⟩

def fetch (b : Ledger) (i : ℕ) := b.pending.fetch i

def remove (b : Ledger) (i : ℕ) : Ledger :=
  {b with pending := b.pending.clear i}

def use (b : Ledger) (i k n : ℕ) : Ledger :=
  {b with pending := b.pending.add i k n}

def input (b : Ledger) (i n : ℕ) (inv : Bool) : Ledger :=
  if inv then {b with neg := b.neg.add i n} else {b with pos := b.pos.add i n}

def adjust (b : Ledger) (c d : ℕ) : Ledger :=
  {b with credit := b.credit + c, debit := b.debit + d}

def base (b : Ledger) (i : ℕ) := (b.pos.exacts i,b.neg.exacts i)

noncomputable def contribution (y : ℕ → ℝ) (i : ℕ) (p : ℕ × ℕ) :=
  ((p.1:ℝ)-p.2)*y (2*i)

noncomputable def value (b : Ledger) (y : ℕ → ℝ) :=
  (b.credit:ℝ) - b.debit +
    (∑ i ∈ Finset.range (2^12), contribution y i (b.base i)) +
    ∑ i ∈ Finset.range (2^16), total (b.pending.rows i) (row y i)

lemma value_zero (y) : zero.value y = 0 := by
  simp [value,zero,base,contribution,total,due,Column.zero,Vault.zero]

lemma value_adjust (b : Ledger) (y c d) :
    (b.adjust c d).value y = b.value y + c - d := by
  simp only [value,adjust,base,Nat.cast_add]
  ring

lemma value_input (b : Ledger) (y) {i : ℕ} (hi : i < 2^12) (n : ℕ) (inv : Bool) :
    (b.input i n inv).value y = b.value y + n * (if inv then -y (2*i) else y (2*i)) := by
  have h := adjust_sum hi (fun j => contribution y j (b.base j))
    (fun j => contribution y j ((b.input i n inv).base j))
    (n * (if inv then -y (2*i) else y (2*i)))
    (by cases inv <;> simp [contribution,base,input,Column.add_eq _ hi] <;> ring)
    (by intro j hj; cases inv <;> simp [base,input,Column.add_eq _ hi,Ne.symm hj])
  unfold value
  rw [h]
  cases inv <;> simp only [input,ite_true,ite_false,Bool.false_eq_true] <;> ring

lemma value_use (b : Ledger) (y) {i k : ℕ} (hi : i < 2^16) (hk : k < 16) (n : ℕ) :
    (b.use i k n).value y = b.value y + n * row y i k := by
  have a := adjust_sum hi (fun j => total (b.pending.rows j) (row y j))
    (fun j => total ((b.pending.add i k n).rows j) (row y j))
    (n * row y i k) (by
      unfold total
      apply adjust_sum hk
      · simp [due,Vault.add_eq _ hi hk,add_mul]
      · intro j hj
        simp [due,Vault.add_eq _ hi hk,Ne.symm hj]) (by
      intro j hj
      congr 1
      ext k'
      simp [Vault.add_eq _ hi hk,Ne.symm hj])
  simp only [value,use,base]
  rw [a,← add_assoc]

lemma value_remove (b : Ledger) (y) {i : ℕ} (hi : i < 2^16) :
    (b.remove i).value y + total (b.fetch i) (row y i) = b.value y := by
  have h : total (b.fetch i) (row y i) = total (b.pending.rows i) (row y i) := by
    unfold total
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [due,fetch,Vault.fetch_eq _ hi (Finset.mem_range.mp hk),due]
  have a := adjust_sum hi (fun j => total (b.pending.rows j) (row y j))
    (fun j => total ((b.pending.clear i).rows j) (row y j))
    (-total (b.pending.rows i) (row y i)) (by
      simp [Vault.clear_eq _ hi,total,due])
    (by intro j hj; simp [Vault.clear_eq _ hi,Ne.symm hj])
  rw [h]
  simp only [value,remove,base]
  rw [a]
  ring

lemma value_transfer (b : Ledger) (y r) {i : ℕ} (hi : i < 2^16) :
    (b.remove i).value y + total (b.fetch i) r = b.value (update y i r) := by
  rw [← value_remove b (update y i r) hi]
  refine congrArg₂ (·+·) ?_ ?_
  · simp only [value,remove]
    refine congrArg₂ (·+·) ?_ ?_
    · refine congrArg₂ (·+·) rfl ?_
      apply Finset.sum_congr rfl
      intro j _
      unfold contribution
      rw [update_agrees y i r j]
    · refine Finset.sum_congr rfl fun j hj => ?_
      by_cases e : j = i
      · subst j
        simp [Vault.clear_eq _ hi,total,due]
      · unfold total
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [update_other y i r e k (Finset.mem_range.mp hk)]
  · unfold total
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [update_same y i r k (Finset.mem_range.mp hk)]

def gap (x : ℕ × ℕ) := (x.1 - x.2) + (x.2 - x.1)

def losses (b : Ledger) : ℕ → ℕ
  | 0 => 0
  | n+1 => gap (b.pos.read n,b.neg.read n) + b.losses n

def wins (b : Ledger) : Bool := b.credit > b.debit + radius * b.losses (2^12)

lemma losses_eq (b : Ledger) {n : ℕ} (hn : n ≤ 2^12) :
    b.losses n = ∑ i ∈ Finset.range n, gap (b.base i) := by
  induction n with
  | zero => simp [losses]
  | succ n ih =>
    rw [losses,Column.read_eq _ hn,Column.read_eq _ hn,ih (by omega),Finset.sum_range_succ,
      add_comm,base]

lemma gap_bound {y : ℕ → ℝ} (hy : Bounded y) (p : ℕ × ℕ) (i : ℕ) :
    -((radius:ℝ) * gap p) ≤ contribution y i p := by
  have ha : |(p.1:ℝ)-p.2| = (gap p:ℝ) := by
    rcases le_total p.2 p.1 with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h]
  apply (abs_le.mp (show |contribution y i p| ≤ (radius:ℝ)*gap p from ?_)).1
  rw [contribution,abs_mul,ha,mul_comm]
  exact mul_le_mul_of_nonneg_right (hy i) (by positivity)

lemma no_win {b : Ledger} {y : ℕ → ℝ} (hy : Bounded y)
    (hz : ∀ i k, row y i k = 0) (he : b.value y ≤ 0) (hw : b.wins = true) : False := by
  have p : (b.debit:ℝ) + (radius:ℝ)*b.losses (2^12) < b.credit := by
    exact_mod_cast (of_decide_eq_true hw : b.debit + radius * b.losses (2^12) < b.credit)
  have q := Finset.sum_le_sum (s := Finset.range (2^12))
    (fun i _ => gap_bound hy (b.base i) i)
  simp only [Finset.sum_neg_distrib,← Finset.mul_sum,← Nat.cast_sum] at q
  simp only [value,total,hz,mul_zero,Finset.sum_const_zero,add_zero] at he
  rw [losses_eq _ le_rfl] at p
  linarith only [q,he,p]

end Ledger
end Shannon.Reverse
