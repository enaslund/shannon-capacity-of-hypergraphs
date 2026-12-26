module

public import Shannon.Integral

@[expose] public section

/-!
# Logarithms in the dual certificate

First we prove the weighted estimate for an addition, including zero shares.
Then we implement the directed logarithm using natural-number arithmetic
and prove the error bounds for the 85 terms and the tail. All logarithms
in the certificate are to base two. `Real.log` denotes the natural logarithm.
-/

open Finset

namespace Shannon

/-- A weighted log-sum estimate for an addition gate. Each child may
already have been replaced by a lower bound on its logarithm. -/
theorem weighted_log_sum {ι : Type*} [Fintype ι]
    {a w lower : ι → ℝ} (ha : ∀ i, 0 < a i) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hl : ∀ i, lower i ≤ rightBound (a i)) :
    ∑ i, w i * (lower i + rightBound (1 / w i)) ≤ rightBound (∑ i, a i) := by
  let T := ∑ i, a i
  have ht : 0 < T := by
    have hne : Nonempty ι := by
      by_contra! he
      simp at hs
    exact Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have point (i : ι) :
      w i * (lower i + rightBound (1 / w i)) * Real.log 2 - w i * Real.log T ≤
        a i / T - w i := by
    rcases (hw i).eq_or_lt with hi | hi
    · simp [← hi, (div_pos (ha i) ht).le]
    have hlog := Real.log_le_sub_one_of_pos (div_pos (ha i) (mul_pos hi ht))
    rw [Real.log_div (ha i).ne' (mul_pos hi ht).ne', Real.log_mul hi.ne' ht.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hi.le
    rw [mul_sub (w i) (_ / _) _, ← mul_div_assoc, mul_div_mul_left _ _ hi.ne'] at hmul
    have hl' := (le_div_iff₀ log2).mp (hl i)
    rw [rightBound, one_div, Real.log_inv]
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ log2.ne']
    linarith [mul_le_mul_of_nonneg_left hl' hi.le]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ point i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_div, hs, show ∑ i, a i = T from rfl, div_self ht.ne'] at hh
  rw [rightBound, le_div_iff₀ log2]
  linarith

namespace Logarithm

/-- One unit in real coordinates is represented by this integer. -/
def scale : ℕ := 2^256

private lemma scale_pos : 0 < scale := by unfold scale; positivity

/-- Truncated power used in the series. The first term is exactly `u`. -/
def power (u : ℕ) : ℕ → ℕ
  | 0 => scale
  | k+1 => power u k * u / scale

lemma power_one (u : ℕ) : power u 1 = u := by
  rw [power, power, Nat.mul_div_cancel_left u scale_pos]

/-- Integer enclosure of `2 * t^(2*i+1) / (2*i+1)`. -/
def term (u i : ℕ) : ℕ := 2 * power u (2*i+1) / (2*i+1)

/-- 256-bit approximation from below to (n-d)/(n+d). -/
def argument (n d : ℕ) : ℕ := (n-d) * scale / (n+d)

/-- Integer lower bound for scale times the natural logarithm. -/
def lnLower (n d : ℕ) : ℕ :=
  ∑ i ∈ range 85, term (argument n d) i

def lnUpper (n d : ℕ) : ℕ := lnLower n d + 7 * 85 + 1

private lemma floor_bounds {n d : ℕ} (hd : 0 < d) :
    (↑(n / d) : ℝ) ≤ (n : ℝ) / d ∧
    (n : ℝ) / d ≤ (↑(n / d) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hd).le

private lemma power_error {u : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/3)
    (h : (u : ℝ) ≤ scale * t ∧ (scale : ℝ) * t ≤ u + 1) (k : ℕ) :
    (power u k : ℝ) ≤ scale * t^k ∧ (scale : ℝ) * t^k ≤ power u k + 3 := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power, pow_succ]
    have hf := floor_bounds (n := power u k * u) scale_pos
    rw [Nat.cast_mul] at hf
    have ht₁ : t^k ≤ 1 := pow_le_one₀ ht (by linarith)
    have hp₁ : (power u k : ℝ) ≤ scale := ih.1.trans
      (by simpa using mul_le_mul_of_nonneg_left ht₁ hs.le)
    constructor
    · refine hf.1.trans ((div_le_iff₀ hs).mpr ?_)
      calc
        _ ≤ ((scale : ℝ) * t^k) * (scale * t) :=
          mul_le_mul ih.1 h.1 (by positivity) (by positivity)
        _ = _ := by ring
    · refine le_trans ?_ (b := ((power u k : ℝ) * u / scale) + 2) (by linarith [hf.2])
      have h₁ := mul_le_mul_of_nonneg_right ih.2 ht
      have h₂ := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α := ℝ) (power u k))
      have h₃ : (power u k : ℝ) * t ≤ power u k * (u : ℝ) / scale + 1 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ hs]
        linarith
      linarith

private lemma term_error {u : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/3)
    (h : (u : ℝ) ≤ scale * t ∧ (scale : ℝ) * t ≤ u + 1) (i : ℕ) :
    (term u i : ℝ) ≤ 2 * scale * (t^(2*i+1) / (2*i + 1)) ∧
    2 * (scale : ℝ) * (t^(2*i+1) / (2*i + 1)) ≤ term u i + 7 := by
  obtain ⟨h₁,h₂⟩ := power_error ht ht' h (2*i+1)
  have hden : (0:ℝ) < 2 * i + 1 := by positivity
  have hf := floor_bounds (n := 2 * power u (2*i+1)) (d := 2*i+1) (by omega)
  push_cast at hf
  rw [← mul_div_assoc]
  unfold term
  constructor
  · exact hf.1.trans (div_le_div_of_nonneg_right (by linarith) hden.le)
  · refine le_trans ?_ (b := (2 * (power u (2*i+1) : ℝ)) / (2*i+1) + 6)
      (by linarith [hf.2])
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hden]
    linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma tail_error {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/3) :
    2 * (scale : ℝ) * (t^171 / (1-t^2)) ≤ 1 := by
  calc
    _ ≤ 2 * (scale : ℝ) * ((1/3:ℝ)^171 / (1-(1/3:ℝ)^2)) := by
      have h₂ := pow_le_pow_left₀ ht ht' 2
      have h₁ := pow_le_pow_left₀ ht ht' 171
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div₀ (by positivity) h₁ (by linarith) (by linarith)
    _ ≤ 1 := by norm_num [scale]

/-- The complete directed enclosure for a mantissa between one and two.
Both endpoints are integers in units of 2^(-256). -/
theorem ln_bounds {n d : ℕ} (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2*d) :
    (lnLower n d : ℝ) ≤ scale * Real.log ((n:ℝ) / d) ∧
    (scale : ℝ) * Real.log ((n:ℝ) / d) ≤ lnUpper n d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (d:ℝ) ≤ n := by exact_mod_cast hlo
  have h₂ : (n:ℝ) ≤ 2*d := by exact_mod_cast hhi
  let t := ((n:ℝ) - d) / (n + d)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (by positivity)
  have ht' : t ≤ 1/3 := (div_le_iff₀ (by positivity : 0 < (n:ℝ) + d)).mpr (by linarith)
  have he : (1+t)/(1-t) = (n:ℝ)/d := by
    rw [div_eq_div_iff (by linarith) hd'.ne']
    unfold t
    field_simp
    ring
  have ha : (argument n d : ℝ) ≤ scale * t ∧ (scale : ℝ) * t ≤ argument n d + 1 := by
    have hf := floor_bounds (n := (n-d)*scale) (d := n+d) (by omega)
    rw [Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_add, mul_comm _ (scale:ℝ),
      mul_div_assoc] at hf
    exact hf
  have hm := Real.sum_range_le_log_div ht (by linarith) 85
  have hM := Real.log_div_le_sum_range_add ht (by linarith) 85
  rw [he] at hm hM
  have hmul : (0:ℝ) ≤ 2 * scale := by positivity
  have hl := Finset.sum_le_sum (s := range 85)
    (fun i _ ↦ (term_error ht ht' ha i).1)
  have hu := Finset.sum_le_sum (s := range 85)
    (fun i _ ↦ (term_error ht ht' ha i).2)
  rw [← Finset.mul_sum] at hl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hu
  unfold lnUpper lnLower
  push_cast
  constructor
  · exact hl.trans ((mul_le_mul_of_nonneg_left hm hmul).trans (le_of_eq (by ring)))
  · have ht₀ := tail_error ht ht'
    have hlast := mul_le_mul_of_nonneg_left hM hmul
    norm_num only [show 2*85+1 = (171:ℕ) by rfl] at hlast
    norm_num only [Nat.cast_ofNat] at hu
    linarith

/-- The integer division uses the upper endpoint for the denominator. -/
def ticks (n d : ℕ) : ℕ := lnLower n d * scale / lnUpper 2 1

private lemma ratio_bound {a b s : ℕ} {u v : ℝ} (hs : 0 < (s : ℝ))
    (hu : (a : ℝ) ≤ s * u) (hv : (s : ℝ) * v ≤ b) (hv' : 0 < v) :
    ((↑(a * s / b) : ℝ) / s) ≤ u / v := by
  have hb : (0:ℝ) < b := (mul_pos hs hv').trans_le hv
  calc
    _ ≤ (((a*s : ℕ) : ℝ) / b) / s :=
      div_le_div_of_nonneg_right Nat.cast_div_le hs.le
    _ = (a : ℝ) / b := by rw [Nat.cast_mul]; field_simp
    _ ≤ (s * u) / (s * v) :=
      div_le_div₀ ((Nat.cast_nonneg _).trans hu) hu (mul_pos hs hv') hv
    _ = _ := mul_div_mul_left _ _ hs.ne'

theorem ticks_lower {n d : ℕ} (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2*d) :
    ((ticks n d : ℝ) / scale) ≤ rightBound ((n:ℝ) / d) := by
  have h₂ := (ln_bounds (n := 2) (d := 1) one_pos (by norm_num) (by norm_num)).2
  rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h₂
  exact ratio_bound (by exact_mod_cast scale_pos) (ln_bounds hd hlo hhi).1 h₂
    (Real.log_pos (by norm_num))

/-- Integer count of units, including a possibly negative power of two. -/
def addExponent (k : ℤ) (n d : ℕ) : ℤ := k * scale + ticks n d

private lemma shift_lower {k : ℤ} {n d : ℕ}
    (hd : 0 < d) (hlo : d ≤ n) (hhi : n ≤ 2*d) :
    (addExponent k n d : ℝ) / scale ≤ k + rightBound ((n:ℝ) / d) := by
  have hs : (0 : ℝ) < scale := by exact_mod_cast scale_pos
  rw [addExponent, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    add_div, mul_div_cancel_right₀ _ hs.ne']
  exact add_le_add le_rfl (ticks_lower hd hlo hhi)

/-- Normalize both arguments with the opposite binary exponent. This
is equivalent to shifting one argument by a difference of bit lengths.
A common integer multiplier of the two arguments cancels before rounding. -/
def logLower (n d : ℕ) : ℤ :=
  let N := n * 2^d.log2
  let D := d * 2^n.log2
  let k := (n.log2 : ℤ) - d.log2
  if N < D then addExponent (k-1) (2*N) D else addExponent k N D

private lemma shifted_identity {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (i j : ℕ) :
    ((i : ℤ) - j : ℤ) + rightBound (((n * 2^j : ℕ) : ℝ) / ((d * 2^i : ℕ) : ℝ)) =
      rightBound ((n:ℝ) / d) := by
  have log2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold rightBound
  push_cast
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul hn'.ne' (by positivity), Real.log_mul hd'.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div hn'.ne' hd'.ne']
  field_simp
  ring

private lemma twice_identity {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    rightBound (((2*n : ℕ) : ℝ) / d) = 1 + rightBound ((n:ℝ)/d) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [rightBound, rightBound, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
    Real.log_mul (by norm_num) (by positivity), add_div, div_self hl]

/-- End-to-end directed approximation for any positive rational n/d. -/
theorem log_lower {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ((logLower n d : ℝ) / scale) ≤ rightBound ((n:ℝ)/d) := by
  let N := n * 2^d.log2
  let D := d * 2^n.log2
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 < D := by unfold D; positivity
  have hu (m : ℕ) : m < 2 * 2^m.log2 := by
    rw [Nat.log2_eq_log_two, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hb (q r : ℕ) (hr : 0 < r) : q * 2^r.log2 ≤ 2 * (r * 2^q.log2) := by
    have h₁ := (hu q).le
    have h₂ := Nat.log2_self_le hr.ne'
    calc
      _ ≤ 2 * 2^q.log2 * r := Nat.mul_le_mul h₁ h₂
      _ = _ := by ring
  rw [← shifted_identity hn hd n.log2 d.log2]
  change ((↑(if N < D then addExponent (↑n.log2 - ↑d.log2 - 1) (2*N) D
    else addExponent (↑n.log2 - ↑d.log2) N D) : ℝ) / scale) ≤
      (↑(↑n.log2 - ↑d.log2 : ℤ) : ℝ) + rightBound ((N:ℝ) / D)
  split
  next h =>
    refine (shift_lower hD (show D ≤ 2 * N from hb d n hn)
      (Nat.mul_le_mul_left 2 h.le)).trans ?_
    rw [twice_identity hN hD, Int.cast_sub _ 1, Int.cast_one]
    linarith
  next h =>
    exact shift_lower hD (le_of_not_gt h) (hb n d hd)

/-- With a negative multiplier, the checker first exchanges numerator
and denominator. -/
theorem signed_lower {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (w : ℝ) :
    (if w < 0 then -w * ((logLower d n : ℝ) / scale)
      else w * ((logLower n d : ℝ) / scale)) ≤ w * rightBound ((n:ℝ)/d) := by
  split
  next hw =>
    refine (mul_le_mul_of_nonneg_left (log_lower hd hn) (neg_nonneg.mpr hw.le)).trans_eq ?_
    rw [show (d:ℝ) / n = ((n:ℝ) / d)⁻¹ by rw [inv_div], rightBound, rightBound,
      Real.log_inv, neg_div, neg_mul_neg]
  next hw => exact mul_le_mul_of_nonneg_left (log_lower hn hd) (le_of_not_gt hw)

end Logarithm

end Shannon
