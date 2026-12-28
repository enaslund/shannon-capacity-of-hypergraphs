module

public import Shannon.Products

@[expose] public section

/-! # Bit masks and third-word completion in seven ternary coordinates -/

namespace Shannon.Ternary

abbrev Word := ℕ × ℕ

def valid (x : Word) : Bool :=
  x.1 < 128 && x.2 < 128 && (x.1 &&& x.2) == 0

def index (x : Word) : ℕ := 128 * x.1 + x.2

def digit (x : Word) (i : Fin 7) : Fin 3 :=
  if x.1.testBit i then 1 else if x.2.testBit i then 2 else 0

def zeros (x : Word) : ℕ := 127 ^^^ (x.1 ||| x.2)

def third (x y : Word) : Word :=
  ((x.1 &&& y.1) ||| (x.2 &&& zeros y) ||| (zeros x &&& y.2),
   (x.2 &&& y.2) ||| (x.1 &&& zeros y) ||| (zeros x &&& y.1))

private lemma bits {x : Word} (hx : valid x) (i : ℕ) :
    (x.1.testBit i && x.2.testBit i) = false := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hx
  simpa using congrArg (fun a : ℕ => a.testBit i) hx.2

private lemma high {x : Word} (hx : valid x) {i : ℕ} (hi : 7 ≤ i) :
    x.1.testBit i = false ∧ x.2.testBit i = false := by
  simp [valid] at hx
  have h : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  exact ⟨Nat.testBit_lt_two_pow (hx.1.1.trans_le h), Nat.testBit_lt_two_pow (hx.1.2.trans_le h)⟩

private lemma digit_table (a b c d e f : Bool) (hx : (a && b) = false)
    (hy : (c && d) = false) (hz : (e && f) = false)
    (h : C3 (if a then 1 else if b then 2 else 0)
      (if c then 1 else if d then 2 else 0) (if e then 1 else if f then 2 else 0)) :
    ((a && c) || (b && !(c || d)) || (!(a || b) && d)) = e ∧
    ((b && d) || (a && !(c || d)) || (!(a || b) && c)) = f := by
  revert a b c d e f
  unfold C3
  decide +kernel

theorem complete {x y z : Word} (hx : valid x) (hy : valid y) (hz : valid z)
    (h : ∀ i, C3 (digit x i) (digit y i) (digit z i)) : third x y = z := by
  have hh (i : ℕ) :
      (third x y).1.testBit i = z.1.testBit i ∧ (third x y).2.testBit i = z.2.testBit i := by
    by_cases hi : i < 7
    · have hm : Nat.testBit 127 i = true := by
        simpa [hi] using (Nat.testBit_two_pow_sub_one (n := 7) i)
      have he := digit_table _ _ _ _ _ _ (bits hx i) (bits hy i) (bits hz i) (h ⟨i,hi⟩)
      simpa [third, zeros, hm] using he
    · obtain ⟨a,b⟩ := high hx (le_of_not_gt hi)
      obtain ⟨c,d⟩ := high hy (le_of_not_gt hi)
      obtain ⟨e,f⟩ := high hz (le_of_not_gt hi)
      simp [third, zeros, a,b,c,d,e,f]
  exact Prod.ext (Nat.eq_of_testBit_eq fun i => (hh i).1) (Nat.eq_of_testBit_eq fun i => (hh i).2)

def mask (l : List Word) : ℕ :=
  l.foldr (fun x m => m ||| (1 <<< index x)) 0

end Shannon.Ternary
