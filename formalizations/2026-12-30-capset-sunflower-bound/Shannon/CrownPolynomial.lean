module

public import Shannon.CrownPower

@[expose] public section

/-!
# Truncating the one-tip comparison

Pull out the large common power before doing any arithmetic. Each
remaining step is one coefficient of a positive polynomial.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target
open scoped Classical

private def term (a b : ℝ) (f : ℕ → ℝ) (n r i : ℕ) :=
  (n.choose i : ℝ) * a^(n-i) * b^i * f (r+i)

private lemma expansion (a b : ℝ) (f : ℕ → ℝ) (n r : ℕ) :
    avg a b f n r = ∑ i ∈ Finset.range (n+1), term a b f n r i := by
  induction n generalizing r with
  | zero => simp [avg,term]
  | succ n ih =>
    have eq (i) (hi : i ∈ Finset.range (n+1)) :
        term a b f (n+1) r (i+1) =
          a * term a b f n r (i+1) + b * term a b f n (r+1) i := by
      unfold term
      rw [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,Nat.add_right_comm r 1 i]
      by_cases h : i < n
      · rw [show n-i = n-(i+1)+1 by omega,pow_succ,pow_succ]
        ring
      · have e := Finset.mem_range.mp hi
        obtain rfl : i = n := by omega
        rw [Nat.choose_succ_self,pow_succ]
        push_cast
        ring
    have s : ∑ i ∈ Finset.range (n+1), term a b f n r (i+1) =
        ∑ i ∈ Finset.range n, term a b f n r (i+1) := by
      rw [Finset.sum_range_succ]
      simp [term]
    rw [avg,ih,ih,Finset.sum_range_succ' (term a b f (n+1) r),Finset.sum_congr rfl eq,
      Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,s,
      Finset.sum_range_succ' (term a b f n r)]
    simp [term,pow_succ]
    ring

def poly (a z p : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => a * poly a z p f n j + (n.choose (j+1) : ℝ) * p * (p*z)^j * f (j+1)

private lemma partialSum (a z p : ℝ) (f : ℕ → ℝ) (n j : ℕ) (h : j ≤ n) (e : f 0 = z) :
    a^(n-j) * poly a z p f n j * z =
      ∑ i ∈ Finset.range (j+1), term a (p*z) f n 0 i := by
  induction j with
  | zero => simp [poly,term,e]
  | succ j ih =>
    rw [Finset.sum_range_succ,← ih (by omega),poly,
      show n-j = n-(j+1)+1 by omega,pow_succ,term,Nat.zero_add,pow_succ]
    ring

theorem truncated {V : Global cap} (t u v : Axial.Contact V) (k j : ℕ)
    {a b z d : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) (hd : 0 < d) :
    let A := a+b+(1-rate t)*z
    A^k * (capacity C3 / 3 * (base t * poly A z (rate t) (price u v z d) (k+j) j)) ≤
      Q V a b z d ^ (k+j) := by
  intro A
  have h : 0 ≤ A := add_nonneg (add_pos ha hb).le (mul_nonneg (rate1 t) hz.le)
  have p := mul_nonneg (rate0 t) hz.le
  have cmp : A^k * poly A z (rate t) (price u v z d) (k+j) j ≤
      avg A (rate t*z) (price u v z d) (k+j) 0 / z := by
    rw [le_div_iff₀ hz,expansion]
    have e := partialSum A z (rate t) (price u v z d) (k+j) j (by omega) rfl
    rw [Nat.add_sub_cancel] at e
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    have := price_pos u v hz d i
    unfold term
    rw [zero_add]
    positivity
  have g := div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num : (0:ℝ) ≤ 3)
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cmp (base0 t)) g).trans
      (comparison t u v (k+j) ha hb hz hd))

end Shannon.Layer.Crown
