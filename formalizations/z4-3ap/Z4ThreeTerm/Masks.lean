module

public import Z4ThreeTerm.Digits

/-!
# Binary masks

Use the low bits of a natural number for the coordinates of a binary
vector. The same linear maps and finite tests serve both constructions.
-/

@[expose] public section

namespace Z4ThreeTerm

theorem cancel {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
    congrArg (fun z => a ^^^ z) h

theorem exchange (a b c d : ℕ) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [← Nat.xor_assoc, Nat.xor_assoc a b c, Nat.xor_comm b c,
    ← Nat.xor_assoc a c b, Nat.xor_assoc _ b d]

/-- A binary linear map given by its columns, from low bit to high bit. -/
def linear : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: L, u => (if u.testBit 0 then a else 0) ^^^ linear L (u >>> 1)

theorem linear_xor (L : List ℕ) (u v : ℕ) :
    linear L (u ^^^ v) = linear L u ^^^ linear L v := by
  induction L generalizing u v with
  | nil => simp [linear]
  | cons a L ih =>
    rw [linear, Nat.testBit_xor, Nat.shiftRight_xor_distrib, ih, linear, linear,
      exchange (if u.testBit 0 then a else 0) (linear L (u >>> 1))]
    cases u.testBit 0 <;> cases v.testBit 0 <;> simp

@[simp] theorem linear_zero (L : List ℕ) : linear L 0 = 0 := by
  induction L <;> simp_all [linear]

theorem xor_cancel {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro e
    exact (cancel (e.trans (Nat.xor_self a).symm)).symm
  · rintro rfl; exact Nat.xor_self _

/-- Read entry i of a table with w bits per entry, low entry first. -/
def get (w tape i : ℕ) := (tape >>> (w * i)) % 2 ^ w

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && every f n

theorem every_iff {f : ℕ → Bool} {n : ℕ} : every f n ↔ ∀ i < n, f i := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h, g⟩ i hi => if e : i = n then e.symm ▸ h else g i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

/-- The half-open range [a, b) of a finite check. -/
def segment (p : ℕ → Bool) (a b : ℕ) := every (fun j => p (a + j)) (b - a)

/-- Split large checks so that the kernel can release each batch separately. -/
theorem halves {p : ℕ → Bool} {a b : ℕ}
    (x : segment p a ((a + b) / 2)) (y : segment p ((a + b) / 2) b) : segment p a b := by
  apply every_iff.mpr
  intro j hj
  by_cases h : a + j < (a + b) / 2
  · exact every_iff.mp x j (by omega)
  have he := every_iff.mp y (a + j - (a + b) / 2) (by omega)
  rwa [show (a + b) / 2 + (a + j - (a + b) / 2) = a + j by omega] at he

theorem cover {p : ℕ → Bool} {b : ℕ} (h : segment p 0 b) (j : ℕ) (hj : j < b) : p j :=
  by simpa using every_iff.mp h j (by omega)

end Z4ThreeTerm
