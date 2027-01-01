module

public import Z4ThreeTerm.Definitions

/-!
# Parity and high bits

The endpoints have the same parity. Their high bits determine the parity
of a midpoint, with no restriction on its high bits.
-/

@[expose] public section

namespace Z4ThreeTerm

def digit (a b : Bool) : ZMod 4 := (if a then 1 else 0) + (if b then 2 else 0)

theorem digit_rule :
    ∀ p h r k q j : Bool, digit p h + digit r k = digit q j + digit q j →
      p = r ∧ q = (p ^^ h ^^ k) := by decide

theorem small_eq {p q d : ℕ} (hp : p < 2 ^ d) (hq : q < 2 ^ d)
    (h : ∀ i : Fin d, p.testBit i.val = q.testBit i.val) : p = q := by
  have e : p % 2 ^ d = q % 2 ^ d := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < d
    · rw [decide_eq_true hi, Bool.true_and, Bool.true_and]
      exact h ⟨i, hi⟩
    · simp [hi]
  rwa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at e

def block {d : ℕ} (p h : ℕ) (i : Fin d) : ZMod 4 := digit (p.testBit i.val) (h.testBit i.val)

theorem block_rule {d p h r k q j : ℕ}
    (hp : p < 2 ^ d) (hr : r < 2 ^ d) (hq : q < 2 ^ d)
    (hh : h < 2 ^ d) (hk : k < 2 ^ d)
    (he : block (d := d) p h + block r k = block q j + block q j) :
    p = r ∧ q = p ^^^ h ^^^ k := by
  have aux (i : Fin d) := digit_rule (p.testBit i.val) (h.testBit i.val)
    (r.testBit i.val) (k.testBit i.val) (q.testBit i.val) (j.testBit i.val) (congrFun he i)
  refine ⟨small_eq hp hr (fun i => (aux i).1), small_eq hq ?_ ?_⟩
  · exact Nat.xor_lt_two_pow (n := d) (Nat.xor_lt_two_pow hp hh) hk
  · intro i
    rw [Nat.testBit_xor, Nat.testBit_xor]
    exact (aux i).2

end Z4ThreeTerm
