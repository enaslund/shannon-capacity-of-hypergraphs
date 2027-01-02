module

public import Shannon.Capture

@[expose] public section

/-!
# Common multipliers

The sequence of available dilations is cofinal for divisibility among
the powers of two or among all positive integers. Using a sequence
makes a common projection possible by taking a maximum of indices.
-/

namespace Shannon

variable [p : Policy] {m n : ℕ}

def multiplier (n : ℕ) : ℕ := if p.unrestricted then 2^n * n.factorial else 2^n

@[simp] lemma multiplier_zero : multiplier 0 = 1 := by simp [multiplier]

@[simp] lemma multiplier_one : multiplier 1 = 2 := by simp [multiplier]

lemma multiplier_pos (n : ℕ) : 0 < multiplier n := by
  unfold multiplier
  split <;> positivity

lemma dyadic_dvd (n : ℕ) : 2^n ∣ multiplier n := by
  unfold multiplier
  split
  · exact dvd_mul_right _ _
  exact dvd_refl _

lemma multiplier_dvd (h : m ≤ n) : multiplier m ∣ multiplier n := by
  unfold multiplier
  split
  · exact Nat.mul_dvd_mul (pow_dvd_pow 2 h) (Nat.factorial_dvd_factorial h)
  exact pow_dvd_pow 2 h

lemma multiplier_mul (m n : ℕ) : multiplier m * multiplier n ∣ multiplier (m+n) := by
  unfold multiplier
  rw [pow_add]
  split
  · rw [mul_mul_mul_comm]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  exact dvd_refl _

lemma cofinal (hp : p.unrestricted) (hn : 0 < n) : n ∣ multiplier n := by
  rw [multiplier,ite_eq_left hp]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial hn le_rfl) _

omit p in
lemma smul_of_dvd {G : Type} [AddCommMonoid G] {x y : G} (hd : m ∣ n)
    (h : m • x = m • y) : n • x = n • y := by
  obtain ⟨k,rfl⟩ := hd
  rw [mul_comm,mul_smul,mul_smul,h]

lemma Captures.of_dvd {G : Type} [MeasurableSpace G] [AddCommGroup G] {E : Set G}
    (h : Captures m E) (hd : m ∣ n) : Captures n E :=
  Tested.mono h fun _ _ _ => smul_of_dvd hd

end Shannon
