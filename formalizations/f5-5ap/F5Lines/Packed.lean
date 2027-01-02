module

public import F5Lines.Masses

/-!
# Cyclic coefficient extraction by integer arithmetic

Pack the coefficients of a polynomial in base B. If the total weight
is below B − 1 then reduction modulo B^m − 1 implements cyclic convolution
without carries. Digit d collects precisely the exponents d modulo m.
-/

@[expose] public section
namespace Shannon.Lines.Mark
open Finset

variable {ι : Type} [Fintype ι] (w k : ι → ℕ) {B : ℕ}

/-- Even a sum of all the lower terms cannot carry into the next digit. -/
theorem no_carry (h : (∑ i, w i) + 1 < B) (d : ℕ) :
    (∑ i, if k i < d+1 then w i * B ^ k i else 0) + 1 < B ^ (d+1) := by
  have hB := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  rw [pow_succ']
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos hB))
  rw [add_mul, one_mul, sum_mul]
  refine Nat.add_le_add (sum_le_sum fun i _ => ?_) (Nat.pow_pos hB)
  split
  · rename_i hi
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (Nat.le_of_lt_succ hi))
  · exact Nat.zero_le _

private theorem extract (h : (∑ i, w i) + 1 < B) (d : ℕ) :
    (∑ i, w i * B ^ k i) / B ^ d % B = ∑ i, if k i = d then w i else 0 := by
  let lo (i) := if k i < d then w i * B ^ k i else 0
  let mid (i) := if k i = d then w i else 0
  let hi (i) := if d < k i then w i * B ^ (k i - (d+1)) else 0
  have split (i) : w i * B ^ k i = lo i + B^d * (mid i + B * hi i) := by
    unfold lo mid hi
    rcases lt_trichotomy (k i) d with e|e|e
    · simp [e, e.ne, e.not_gt]
    · simp [e, mul_comm]
    · simp only [e.not_gt, e.ne', e, ↓reduceIte, zero_add]
      conv_lhs => rw [← Nat.add_sub_of_le e, pow_add, pow_succ]
      ring
  have hm : ∑ i, mid i < B :=
    lt_of_le_of_lt (sum_le_sum fun i _ => by dsimp [mid]; split <;> simp) (Nat.lt_of_succ_lt h)
  have hl : ∑ i, lo i < B^d := by
    unfold lo
    cases d with
    | zero => simp
    | succ n => exact Nat.lt_of_succ_lt (no_carry w k h n)
  simp_rw [split]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h)),
    Nat.div_eq_of_lt hl, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hm]

theorem cyclic (h : (∑ i, w i) + 1 < B) (m d : ℕ) (hm : 0 < m) :
    (∑ i, w i * B ^ k i) % (B ^ m - 1) / B ^ d % B =
      ∑ i, if k i % m = d then w i else 0 := by
  have hB := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hp : 1 ≡ B ^ m [MOD B ^ m - 1] :=
    (Nat.modEq_iff_dvd' (Nat.pow_pos hB)).mpr (dvd_refl _)
  have red (n : ℕ) : B ^ (n % m) ≡ B ^ n [MOD B ^ m - 1] := by
    nth_rw 2 [← Nat.mod_add_div n m]
    rw [pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (B ^ (n % m))).mul (hp.pow (n / m))
  have eq (s : Finset ι) :
      ∑ i ∈ s, w i * B ^ (k i % m) ≡ ∑ i ∈ s, w i * B ^ k i [MOD B ^ m - 1] := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact ((Nat.ModEq.refl _).mul (red _)).add ih
  have hl : ∑ i, w i * B ^ (k i % m) < B ^ m - 1 := by
    obtain _|m := m
    · contradiction
    have hu := no_carry w (fun i => k i % (m+1)) h m
    simp only [Nat.mod_lt _ hm, ↓reduceIte] at hu
    omega
  rw [← show _ % _ = _ from eq univ, Nat.mod_eq_of_lt hl]
  exact extract w _ h d

/-- Read digit j in base 2^b. -/
def readDigit (b x j : ℕ) := (x >>> (b*j)) &&& (2^b-1)

theorem readDigit_eq (b x j : ℕ) : readDigit b x j = x / (2^b)^j % 2^b := by
  rw [readDigit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

/-- Move the first n digits of x to the bit positions specified by e. -/
def repack (b : ℕ) (e : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => repack b e x j + (readDigit b x j <<< e j)

theorem repack_eq {b n : ℕ} (e : ℕ → ℕ) (h : (∑ i, w i) + 1 < 2^b)
    (hk : ∀ i, k i < n) :
    repack b e (∑ i, w i * (2^b)^k i) n = ∑ i, w i * 2^e (k i) := by
  have hr (x n : ℕ) : repack b e x n = ∑ j ∈ range n, readDigit b x j * 2^e j := by
    induction n with
    | zero => simp [repack]
    | succ n ih => rw [repack, sum_range_succ, ih, Nat.shiftLeft_eq]
  rw [hr]
  simp_rw [readDigit_eq, extract w k h, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_range, hk, ↓reduceIte]

/-- Fold at bit k. The high part and low part have equal place value
modulo 2^k − 1. -/
def wrap (k x : ℕ) := (x &&& (2^k-1)) + (x >>> k)

theorem wrap_eq (k x : ℕ) : wrap k x ≡ x [MOD 2^k-1] := by
  have h : 1 ≡ 2^k [MOD 2^k-1] :=
    (Nat.modEq_iff_dvd' (Nat.two_pow_pos k)).mpr (dvd_refl _)
  rw [wrap, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simpa only [one_mul, Nat.mod_add_div] using
    (Nat.ModEq.refl (x % 2^k)).add (h.mul_right (x / 2^k))

/-- Fold after each multiplication to keep the intermediate integers small. -/
def eleventh (k x : ℕ) :=
  let a := wrap k (wrap k x)
  let b := wrap k (a*a)
  let c := wrap k (b*b)
  let d := wrap k (c*a)
  let e := wrap k (d*d)
  wrap k (e*a) % (2^k-1)

theorem eleventh_eq (k x : ℕ) : eleventh k x = x^11 % (2^k-1) := by
  have a := (wrap_eq k _).trans (wrap_eq k x)
  have b := (wrap_eq k _).trans (a.mul a)
  have c := (wrap_eq k _).trans (b.mul b)
  have d := (wrap_eq k _).trans (c.mul a)
  have e := (wrap_eq k _).trans (d.mul d)
  rw [show x^11 = (x*x*(x*x)*x)*(x*x*(x*x)*x)*x by ring]
  exact (wrap_eq k _).trans (e.mul a)

end Shannon.Lines.Mark
