module

public import F7.Tangent

/-!
# Packing a vector of logarithmic derivatives

Use base B large enough to contain each coefficient. The encoding is
linear even before the coefficient bound is checked. Decoding is used
only once per inequality, after checking the bound.
-/

@[expose] public section
namespace Shannon.Seven

def coords := Finset.range 21

noncomputable def dot (g : ℕ → ℕ) (L : ℕ → ℝ) : ℝ :=
  ∑ i ∈ coords, (g i : ℝ) * L i

lemma dot_add (g h : ℕ → ℕ) (L : ℕ → ℝ) :
    dot (fun i => g i + h i) L = dot g L + dot h L := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_smul (a : ℕ) (g : ℕ → ℕ) (L : ℕ → ℝ) :
    dot (fun i => a * g i) L = a * dot g L := by
  simp [dot, Finset.mul_sum, mul_assoc]

def spike (i a j : ℕ) := if j = i then a else 0

lemma dot_spike (i a : ℕ) (L : ℕ → ℝ) (hL : ∀ j ≥ 21, L j = 0) :
    dot (spike i a) L = a * L i := by
  simp only [dot, coords, spike, apply_ite Nat.cast, Nat.cast_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  next h => rw [hL _ (by omega), mul_zero]

namespace Coeff

def pack (B : ℕ) (g : ℕ → ℕ) := ∑ i ∈ coords, B ^ i * g i
def get (B n i : ℕ) := n / B^i % B

lemma combine (B a b : ℕ) (g h : ℕ → ℕ) :
    pack B (fun i => a * g i + b * h i) = a * pack B g + b * pack B h := by
  simp only [pack, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a, mul_left_comm b]

lemma singleton (B i a : ℕ) : pack B (spike i a) = if i < 21 then B^i * a else 0 := by
  simp [pack, spike, coords, mul_ite]

private lemma small {B : ℕ} {g : ℕ → ℕ} (h : ∀ i, g i < B) (n : ℕ) :
    ∑ i ∈ Finset.range n, B ^ i * g i < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    refine (Nat.add_lt_add_right ih _).trans_le ?_
    rw [add_comm, ← mul_add_one]
    exact Nat.mul_le_mul_left _ (h n)

lemma unpack {B : ℕ} {g : ℕ → ℕ} (h : ∀ i, g i < B) {i : ℕ} (hi : i < 21) :
    get B (pack B g) i = g i := by
  have hb : 0 < B := (Nat.zero_le _).trans_lt (h 0)
  suffices ∀ n, i < n → get B (∑ j ∈ Finset.range n, B ^ j * g j) i = g i from this 21 hi
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases he : n = i
    · subst n
      rw [get, Nat.add_mul_div_left _ _ (pow_pos hb i), Nat.div_eq_of_lt (small h i),
        zero_add, Nat.mod_eq_of_lt (h i)]
    have lt : i < n := by omega
    have pw : B ^ n = B ^ i * (B * B ^ (n-i-1)) := by
      rw [← pow_succ', ← pow_add, show i + (n-i-1+1) = n by omega]
    rw [pw, mul_assoc, get, Nat.add_mul_div_left _ _ (pow_pos hb i), mul_assoc,
      Nat.add_mul_mod_self_left]
    exact ih lt

end Coeff
end Shannon.Seven
