module

public import Shannon.LogTangent

@[expose] public section

/-!
# A geometric mean in a numerical certificate

If a comparison on a product gives a bound on a power, supply a
rounded-down root at the reference point. Its only check is an integer
power comparison. The log coefficients are averaged with the original
multiplicities.
-/

namespace Shannon.Tangent.Price

def mean (m n r : ℕ) (a b : Price) : Price :=
  if a.ref = 0 ∨ b.ref = 0 ∨ denom ≤ max a.terms.bound b.terms.bound ∨
      a.ref ^ m * b.ref ^ n < r ^ (m + n) then ⟨0, .zero, 0⟩ else
    ⟨r, combine m n a.terms b.terms, max a.fee b.fee + allowance⟩

private lemma logs {m n r a b : ℕ} {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (_ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : u ^ m * v ^ n ≤ t ^ (m + n)) (e : r ^ (m + n) ≤ a ^ m * b ^ n) :
    (m : ℝ) * (Real.log u - Real.log (a / (scale : ℝ))) +
      n * (Real.log v - Real.log (b / (scale : ℝ))) ≤
    ((m : ℝ) + n) * (Real.log t - Real.log (r / (scale : ℝ))) := by
  have lo := Real.log_le_log (by positivity) h
  have f : (r : ℝ) ^ (m + n) ≤ (a : ℝ) ^ m * (b : ℝ) ^ n := by exact_mod_cast e
  have hi := Real.log_le_log (by positivity) f
  simp only [Real.log_mul (by positivity : u ^ m ≠ 0) (by positivity : v ^ n ≠ 0),
    Real.log_mul (by positivity : (a : ℝ) ^ m ≠ 0) (by positivity : (b : ℝ) ^ n ≠ 0),
    Real.log_pow, Nat.cast_add] at lo hi
  rw [Real.log_div (by positivity) scale_pos.ne', Real.log_div (by positivity) scale_pos.ne',
    Real.log_div (by positivity) scale_pos.ne']
  linarith only [lo, hi]

theorem Valid.mean {x : ℕ → ℝ} (hx : Bounded x) {a b : Price} {u v t : ℝ}
    (ha : Valid x a u) (hb : Valid x b v) {m n : ℕ} (r : ℕ) (hmn : 0 < m + n)
    (ht : 0 < t) (h : u ^ m * v ^ n ≤ t ^ (m + n)) : Valid x (Price.mean m n r a b) t := by
  refine ⟨ht, ?_⟩
  unfold Price.mean
  split
  · simp
  next e =>
    simp only [not_or, not_le, not_lt] at e
    obtain ⟨A, B, E, F⟩ := e
    have ap := Nat.pos_of_ne_zero A
    have bp := Nat.pos_of_ne_zero B
    obtain ⟨g, hg, eg⟩ := ha.2 ap
    obtain ⟨k, hk, ek⟩ := hb.2 bp
    obtain ⟨z, hz, d⟩ := hg.combine hx hk E hmn
    intro hr
    refine ⟨z, hz, ?_⟩
    have p := (sub_le_sub_left (Nat.cast_le.mpr (le_max_left a.fee b.fee)) g).trans eg
    have q := (sub_le_sub_left (Nat.cast_le.mpr (le_max_right a.fee b.fee)) k).trans ek
    simp only [Nat.cast_add]
    apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ) + n by exact_mod_cast hmn)
    linarith only [d, mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left (logs ha.1 hb.1 ht ap bp hr h F) scale_pos.le]

end Shannon.Tangent.Price
