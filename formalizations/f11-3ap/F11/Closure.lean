module

public import F11.GuardData

/-! Closure of the guard tables and the terminal exclusions. -/

@[expose] public section
namespace Shannon.F11
open Data

def last (i : ℕ) : Word := [(terminal i).1,(terminal i).2]

def live (i : ℕ) := state i < 47 ∧ state i ≠ 17

instance (i : ℕ) : Decidable (live i) := by unfold live; infer_instance

def terminalTest (g : Triple) : Bool :=
  let t (k : ℕ) := scale (coeff k) (last (state k))
  let x := t g.1
  let y := t g.2.1
  let z := t g.2.2
  decide (live g.1 ∧ live g.2.1 ∧ live g.2.2) &&
    !(x.headD 0 + y.headD 0 + z.headD 0 == 0 &&
      x.tail.headD 0 + y.tail.headD 0 + z.tail.headD 0 == 0)

def batch (t : Table) (f : Triple → Bool) (n j : ℕ) :=
  (List.range n).all fun k => decide (t.count ≤ n*j+k) || f (t.get (n*j+k))

lemma batches {t : Table} {f : Triple → Bool} (n k : ℕ)
    (hn : 0 < n) (hk : t.count ≤ n*k) (h : ∀ j : Fin k, batch t f n j = true) :
    ∀ i < t.count, f (t.get i) = true := by
  intro i hi
  have hq : i/n < k := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm]; exact hi.trans_le hk)
  have hm := List.all_eq_true.mp (h ⟨_,hq⟩) _ (List.mem_range.mpr (Nat.mod_lt i hn))
  simpa [Nat.div_add_mod,hi.not_ge] using hm

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem terminals : ∀ i < guards0.count, terminalTest (guards0.get i) = true := by
  refine batches 210 6 (by decide) (by decide) ?_
  intro j
  fin_cases j <;> decide +kernel

theorem first_digit : ∀ i < guards0.count, propagates arcs0 guards1 (guards0.get i) = true := by
  refine batches 210 6 (by decide) (by decide) ?_
  intro j
  fin_cases j <;> decide +kernel

theorem second_digit : ∀ i < guards1.count, propagates arcs1 guards2 (guards1.get i) = true := by
  refine batches 190 8 (by decide) (by decide) ?_
  intro j
  fin_cases j <;> decide +kernel

theorem third_digit : ∀ i < guards2.count, propagates arcs2 guards0 (guards2.get i) = true := by
  refine batches 170 6 (by decide) (by decide) ?_
  intro j
  fin_cases j <;> decide +kernel

lemma holds_last : Holds guards0 (fun i w => w = last i) := by
  intro i hi x y z hx hy hz e
  obtain ⟨_,rfl,rfl⟩ := hx
  obtain ⟨_,rfl,rfl⟩ := hy
  obtain ⟨_,rfl,rfl⟩ := hz
  have hn := (Bool.and_eq_true_iff.mp (terminals i hi)).2
  simp only [Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,beq_iff_eq] at hn
  exact hn ⟨e.1,e.2.1⟩

def sweep (S : Family) := extend arcs0 (extend arcs1 (extend arcs2 S))

theorem holds_next {S U : Family} (hs : Holds guards0 S)
    (sub : ∀ i, i < 47 → i ≠ 17 → ∀ x, U i x → sweep S i x) : Holds guards0 U := by
  have h := propagate first_digit (propagate second_digit (propagate third_digit hs))
  have lift {i x} (hi : live i) (hx : Reads U i x) : Reads (sweep S) i x := by
    obtain ⟨_,hu,rfl⟩ := hx
    exact ⟨_,sub _ hi.1 hi.2 _ hu,rfl⟩
  intro i hi x y z hx hy hz
  obtain ⟨a,b,c⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (terminals i hi)).1
  exact h i hi (lift a hx) (lift b hy) (lift c hz)

end Shannon.F11
