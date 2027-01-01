module

public import Shannon.Ledger

@[expose] public section

/-!
# A kernel-friendly finite sum

The sum is broken into blocks to keep the recursion shallow.
Reducing array indices before lookup lets the kernel reuse the
same expression for all entries sharing a column. Intermediate
products can optionally be reduced modulo a common multiple.
-/

namespace Shannon.TernaryCorner.Fold
open Finset Table Factors

def memo (f : ℕ → ℕ) (i : ℕ) : ℕ := Nat.casesOn i (f 0) (fun k => f (Nat.succ k))
theorem memo_eq (f : ℕ → ℕ) : memo f = f := by ext i; cases i <;> rfl

def run (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.add (run f a n) (f (Nat.add a n))

theorem run_eq (f a n) : run f a n = ∑ i ∈ range n, f (a+i) := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,sum_range_succ,ih]; rfl

def bulk (f : ℕ → ℕ) (n : ℕ) :=
  Nat.add (run (fun k => run f (Nat.mul 64 k) 64) 0 (Nat.div n 64))
    (run f (Nat.mul 64 (Nat.div n 64)) (Nat.mod n 64))

theorem bulk_eq (f n) : bulk f n = ∑ i : Fin n, f i.val := by
  have h (k) : run (fun i => run f (Nat.mul 64 i) 64) 0 k = ∑ i ∈ range (64*k), f i := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      rw [run,ih,Nat.mul_succ,sum_range_add,Nat.add_eq,Nat.add_eq,zero_add,run_eq]
      rfl
  rw [Fin.sum_univ_eq_sum_range,bulk,h,run_eq,Nat.add_eq,Nat.mul_eq,
    ← sum_range_add]
  exact congrArg (fun k => ∑ i ∈ range k, f i) (Nat.div_add_mod n 64)

/-- Check consecutive pieces separately to bound peak memory. -/
def violations (d : Table) (b k : ℕ) :=
  let a := 1024*k
  bulk (fun i => if d.valid b (a+i) then 0 else 1) (min 1024 (d.rows-a))

theorem valid_of_checks (d : Table) (b n : ℕ) (size : d.rows ≤ 1024*n)
    (h : ∀ k : Fin n, violations d b k.val = 0) : d.Valid b := by
  intro i
  have t := i.isLt
  have e := h ⟨i.val/1024, by omega⟩
  simp only [violations,bulk_eq,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at e
  specialize e ⟨i.val%1024, by omega⟩ (mem_univ _)
  simpa only [Nat.div_add_mod,ite_eq_left_iff,one_ne_zero,imp_false,not_not] using e

def column (m : ℕ) (l : Factors ℕ) (j : J) (c : ℕ) := Nat.mod
  (Nat.mul (Nat.mul (memo (l.B j) (source c)) (memo l.C (select c 0)))
    (Nat.mul (memo l.C (select c 1)) (memo l.C (select c 2)))) m

def product (m : ℕ) (l : Factors ℕ) (e : Entry) :=
  Nat.mul (Nat.mul (memo (column m l 0) (e 0)) (memo (column m l 1) (e 1)))
    (memo (column m l 2) (e 2))

def subtotal (l : Factors ℕ) (c : ℕ) :=
  Nat.add (Nat.add (memo l.Z (select c 0)) (memo l.Z (select c 1))) (memo l.Z (select c 2))

def timesSum (m : ℕ) (l : Factors ℕ) (e : Entry) :=
  let sub := memo (subtotal l)
  Nat.mul (product m l e) (Nat.add (Nat.add (sub (e 0)) (sub (e 1))) (sub (e 2)))

def totals (m : ℕ) (d : Table) (l : Factors ℕ) :=
  (bulk (fun i => product m l (d.entry i)) d.rows, bulk (fun i => timesSum m l (d.entry i)) d.rows)

variable {n m : ℕ} {l L : Factors ℕ}

theorem sum_mod {I : Type} (s : Finset I) {a b : I → ℕ}
    (e : ∀ i, a i ≡ b i [MOD n]) : (∑ i ∈ s, a i) ≡ (∑ i ∈ s, b i) [MOD n] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (e i).add ih

structure Same (n : ℕ) (l L : Factors ℕ) : Prop where
  B : ∀ j r, l.B j r ≡ L.B j r [MOD n]
  C : ∀ r, l.C r ≡ L.C r [MOD n]
  Z : ∀ r, l.Z r ≡ L.Z r [MOD n]

private theorem Same.product_eq (k : Same n l L) (h : n ∣ m) (e : Entry) :
    product m l e ≡ factor L.B L.C e [MOD n] := by
  have v (j : J) : column m l j (e j.val) ≡
      L.B j (input e j.val) * ∏ t : J, L.C (pick e t.val j.val) [MOD n] := by
    simp only [column,memo_eq,Fin.prod_univ_three]
    apply (Nat.ModEq.of_dvd h (Nat.mod_modEq _ _)).trans
    have r := ((k.B j (input e j.val)).mul (k.C (pick e 0 j.val))).mul
      ((k.C (pick e 1 j.val)).mul (k.C (pick e 2 j.val)))
    simpa only [Nat.mul_eq,mul_assoc,pick,input] using! r
  rw [factor,prod_comm (f := fun t j : J => L.C (pick e t.val j.val)),
    ← prod_mul_distrib,Fin.prod_univ_three]
  simp only [product,memo_eq]
  exact ((v 0).mul (v 1)).mul (v 2)

private theorem Same.timesSum_eq (k : Same n l L) (h : n ∣ m) (e : Entry) :
    timesSum m l e ≡ factor L.B L.C e * charge L.Z e [MOD n] := by
  rw [charge,sum_comm]
  simp only [timesSum,subtotal,memo_eq,Fin.sum_univ_three]
  have a (i j u) := ((k.Z i).add (k.Z j)).add (k.Z u)
  exact (k.product_eq h e).mul (((a _ _ _).add (a _ _ _)).add (a _ _ _))

theorem Same.totals_eq (k : Same n l L) (h : n ∣ m) (d : Table) :
    (totals m d l).1 ≡ L.first d [MOD n] ∧ (totals m d l).2 ≡ L.second d [MOD n] := by
  simp only [totals,bulk_eq,first,second]
  exact ⟨sum_mod _ fun _ => k.product_eq h _,sum_mod _ fun _ => k.timesSum_eq h _⟩

def normTest (d : Table) (l : Factors ℕ) :=
  let z := totals 0 d l
  top z.1 z.2 ≤ 300*den

instance (d l) : Decidable (normTest d l) := by unfold normTest; infer_instance

theorem small_of_test (d l) (h : normTest d l) : Small d l := by
  have e : Same 0 l l := ⟨fun _ _ => .refl _,fun _ => .refl _,fun _ => .refl _⟩
  obtain ⟨a,b⟩ := e.totals_eq (dvd_refl _) d
  simp only [Nat.ModEq,Nat.mod_zero] at a b
  simpa only [normTest,a,b,Factors.Small] using h

end Shannon.TernaryCorner.Fold
