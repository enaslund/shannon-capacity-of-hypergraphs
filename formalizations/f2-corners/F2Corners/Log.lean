module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Integer enclosures of logarithms

Read 40 fractional bits of a binary logarithm by squaring a mantissa
in [1, 2). Store the mantissa with 50 fractional bits, rounding down.
Ten guard bits more than cover all the rounding errors. Two units in
the last place cover those errors and the discarded tail.
-/

@[expose] public section
namespace F2Corners.Log

def grid : ℕ := 2 ^ 50
def scale : ℕ := 2 ^ 40
def digit (v : ℕ) : ℕ := if 2 * grid * grid ≤ v * v then 1 else 0

def frac : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v =>
    let b := digit v
    b * 2^n + frac n ((v*v) >>> (50+b))

/-- Matching on the count first also lets kernel reduction share
the calculation between rows having equal counts. -/
def estimate : ℕ → ℕ
  | 0 => 0
  | v+1 =>
    let k := (v+1).log2
    k * scale + frac 40 (((v+1) * grid) >>> k)

open Real

noncomputable def factor : ℝ := scale / log 2

lemma ln2 : (1 : ℝ) / 2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [log_inv] at h
  linarith

lemma factor_pos : 0 < factor := by
  unfold factor
  exact div_pos (by norm_num [scale]) (log_pos (by norm_num))

private lemma rounded {a k : ℕ}
    (hl : grid * 2^k ≤ a) (hu : a < 2 * grid * 2^k) :
    let w := a >>> k
    grid ≤ w ∧ w < 2 * grid ∧
    (log w + k * log 2 ≤ log a ∧ log a ≤ log w + k * log 2 + 1 / grid) := by
  rw [Nat.shiftRight_eq_div_pow]
  let w := a / 2^k
  have lw : grid ≤ w := (Nat.le_div_iff_mul_le (by positivity)).mpr hl
  have hw : 0 < w := lt_of_lt_of_le (by norm_num [grid]) lw
  have ha : 0 < a := lt_of_lt_of_le (by unfold grid; positivity) hl
  refine ⟨lw, (Nat.div_lt_iff_lt_mul (by positivity)).mpr hu, ?_, ?_⟩
  · have t := log_le_log (by positivity : (0 : ℝ) < w * 2^k)
      (by exact_mod_cast Nat.div_mul_le_self a (2^k) : (w : ℝ) * 2^k ≤ a)
    rw [log_mul (by positivity) (by positivity), log_pow] at t
    exact t
  · have h : (a : ℝ) < 2^k * (w+1 : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ a (Nat.two_pow_pos k)
    have t := log_le_log (by positivity : (0 : ℝ) < a) h.le
    rw [log_mul (by positivity) (by positivity), log_pow] at t
    have s := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((w : ℝ) + 1) / w)
    rw [log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at s
    have e : 1 / (w : ℝ) ≤ 1 / (grid : ℝ) :=
      one_div_le_one_div_of_le (by norm_num [grid]) (by exact_mod_cast lw)
    change log a ≤ log w + k * log 2 + 1 / grid
    linarith

private lemma digit_bounds {v : ℕ} (hl : grid ≤ v) (hu : v < 2 * grid) :
    grid * 2 ^ (50 + digit v) ≤ v*v ∧ v*v < 2 * grid * 2 ^ (50 + digit v) := by
  have lo := Nat.mul_le_mul hl hl
  have hi := Nat.mul_lt_mul_of_lt_of_lt hu hu
  rw [pow_add, ← show grid = 2^50 from rfl]
  unfold digit
  split <;> norm_num <;> constructor <;> nlinarith

private lemma frac_bounds (n v : ℕ) (hl : grid ≤ v) (hu : v < 2 * grid) :
    frac n v * log 2 ≤ 2^n * (log v - log grid) ∧
      2^n * (log v - log grid) ≤ frac n v * log 2 + log 2 + (2^n - 1) / grid := by
  have hg : (0 : ℝ) < grid := by norm_num [grid]
  have hv := hg.trans_le (Nat.cast_le.mpr hl)
  induction n generalizing v with
  | zero =>
    have lo := log_le_log hg (Nat.cast_le.mpr hl)
    have hi := log_le_log hv (Nat.cast_le.mpr hu.le)
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) hg.ne'] at hi
    rw [frac, pow_zero]
    push_cast
    simp only [sub_self, zero_div]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨l,h⟩ := digit_bounds hl hu
    obtain ⟨lw,hw,lo,hi⟩ := rounded l h
    obtain ⟨p,q⟩ := ih _ lw hw (hg.trans_le (Nat.cast_le.mpr lw))
    rw [Nat.cast_mul, log_mul hv.ne' hv.ne', Nat.cast_add] at lo hi
    have e : log grid = 50 * log 2 := by
      rw [grid, Nat.cast_pow, Nat.cast_ofNat, log_pow]; norm_num
    rw [← sub_le_iff_le_add'] at hi
    push_cast at lo hi
    rw [frac, pow_succ]
    push_cast
    have g := mul_le_mul_of_nonneg_left lo (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) n)
    have t := mul_le_mul_of_nonneg_left hi (pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) n)
    rw [e] at p q ⊢
    simp only [div_eq_mul_inv] at q t ⊢
    constructor <;> linarith only [p,q,g,t]

/-- A kernel-computable lower bound, with an explicit uniform error. -/
theorem bounds (v : ℕ) :
    estimate v ≤ factor * log v ∧ factor * log v ≤ estimate v + (2 : ℝ) := by
  by_cases h : v = 0
  · subst v
    simp [estimate]
  have est : estimate v = v.log2 * scale + frac 40 ((v * grid) >>> v.log2) := by
    cases v
    · contradiction
    · rfl
  have low : grid * 2^v.log2 ≤ v * grid := by
    rw [mul_comm grid]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le h)
  have high : v * grid < 2 * grid * 2^v.log2 := by
    have t := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := v)) (by norm_num [grid] : 0 < grid)
    rw [pow_succ] at t
    exact t.trans_eq (by ring)
  obtain ⟨lw,hw,lo,hi⟩ := rounded low high
  obtain ⟨p,q⟩ := frac_bounds 40 _ lw hw
  have hg : (0 : ℝ) < grid := by norm_num [grid]
  rw [Nat.cast_mul, log_mul (by exact_mod_cast h) hg.ne'] at lo hi
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  rw [est]
  unfold factor
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp]
  norm_num only [scale, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have eps : ((2:ℝ)^40 - 1) / grid + 2^40 * (1 / grid : ℝ) ≤ log 2 :=
    le_trans (by norm_num [grid]) ln2
  constructor <;> linarith only [p,q,lo,hi,eps]

end F2Corners.Log
