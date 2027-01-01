module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Eval

@[expose] public section

/-!
# Directed estimates for log ratios

A payment is split in integer units. The price of a split includes the
logarithm of a rational number, often very close to one. For a more
distant ratio we take out powers of two and walk up the grid starting
at 128. Only the last, short step depends on the full input precision.
The rational lower bound agrees with log through degree five at one.
The derivative of the error changes sign there, so this is a global bound.
-/

namespace Shannon.Flower.Stream

open Set

noncomputable section

private def gap (x : ℝ) :=
  Real.log x - (x - 1) * (10 * x ^ 2 + 19 * x + 1) / (3 * x * (x ^ 2 + 6 * x + 3))

private lemma derived {x : ℝ} (hx : 0 < x) :
    HasDerivAt gap ((x - 1) ^ 5 / (x ^ 2 * (x ^ 2 + 6 * x + 3) ^ 2)) x := by
  have h := hasDerivAt_id' x
  have num := (h.sub_const 1).mul ((((h.pow 2).const_mul 10).add (h.const_mul 19)).add_const 1)
  have den := (h.const_mul 3).mul (((h.pow 2).add (h.const_mul 6)).add_const 3)
  have h₀ : 3 * x * (x ^ 2 + 6 * x + 3) ≠ 0 := by positivity
  convert! (Real.hasDerivAt_log hx.ne').sub (num.div den h₀) using 1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

private lemma lower {x : ℝ} (hx : 0 < x) :
    (x - 1) * (10 * x ^ 2 + 19 * x + 1) / (3 * x * (x ^ 2 + 6 * x + 3)) ≤ Real.log x := by
  have diff : DifferentiableOn ℝ gap (Ioi 0) :=
    fun _ h => (derived h).differentiableAt.differentiableWithinAt
  have h : IsMinOn gap (Ioi 0) 1 := by
    refine isMinOn_Ioi_of_deriv (derived zero_lt_one).continuousAt
      (diff.mono Ioo_subset_Ioi_self) (diff.mono (Ioi_subset_Ioi zero_le_one)) ?_ ?_
    · intro t ht
      rw [(derived ht.1).deriv, pow_succ]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.2.le)) (by positivity)
    · intro t ht
      rw [(derived (zero_lt_one.trans ht)).deriv]
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt ht)) _) (by positivity)
  simpa [gap, sub_nonneg] using h hx

private lemma logOffset {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (10 * a ^ 2 + 19 * a * b + b ^ 2) / (3 * a * (a ^ 2 + 6 * a * b + 3 * b ^ 2)) ≤
      Real.log a - Real.log b := by
  rw [← Real.log_div ha.ne' hb.ne']
  refine le_trans (le_of_eq ?_) (lower (div_pos ha hb))
  field_simp

end

/-! ## Integer estimates for the logarithms of ratios -/

def precision : ℕ := 10 ^ 17

structure Lower where
  gain : ℕ
  loss : ℕ

def rise (a b : ℕ) := (a - b) * (10 * a ^ 2 + 19 * a * b + b ^ 2) *
    precision / (3 * a * (a ^ 2 + 6 * a * b + 3 * b ^ 2))
def fall (a b : ℕ) := (b - a) * (10 * a ^ 2 + 19 * a * b + b ^ 2) *
    precision / (3 * a * (a ^ 2 + 6 * a * b + 3 * b ^ 2)) + 1

def stair : ℕ → ℕ
  | 0 => 0
  | k + 1 => stair k + rise (129 + k) (128 + k)

def descent : ℕ → ℕ
  | 0 => 0
  | k + 1 => descent k + fall (128 + k) (129 + k)

/-- Digit i is the lower estimate for log ((128 + i) / 128), scaled by
`precision`. The proof of `checked` verifies the digits in the kernel. -/
def table : ℕ :=
  eval% (List.range 384).foldr (fun i t => (t <<< 60) + stair i) (0 : ℕ)

def get (i : ℕ) := (table >>> (60 * i)) % (2 ^ 60)
def loTwo : ℕ := eval% stair 128
def hiTwo : ℕ := eval% descent 128

def longer (a b i j : ℕ) : Lower :=
  let u := (256 * a) <<< j
  let v := b <<< i
  let t := u / v
  if 128 ≤ t ∧ t < 512 then
    ⟨get (t - 128) + rise u (v * t) + i * loTwo, (j + 1) * hiTwo⟩
  else ⟨0, precision * b⟩

/-- The logarithm of the integer quotient chooses the power of two.
The range test in `longer` checks the resulting index. -/
def ratio (a b : ℕ) : Lower :=
  if a = b then ⟨0, 0⟩
  else if a < b then
    if 128 * (b - a) ≤ a then ⟨0, fall a b⟩ else longer a b 0 (Nat.log2 (b / a))
  else if 128 * (a - b) ≤ b then ⟨rise a b, 0⟩ else longer a b (Nat.log2 (a / b)) 0

lemma precision_pos : (0 : ℝ) < precision := by norm_num [precision]

open Real
variable {a b : ℕ}

lemma rise_le (hb : 0 < b) (h : b ≤ a) :
    (rise a b : ℝ) ≤ precision * (log a - log b) := by
  have ha := hb.trans_le h
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logOffset h₁ h₂) precision_pos.le)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rw [mul_comm (precision : ℝ), mul_assoc ((a : ℝ) - b)]
  have h₃ := Nat.div_mul_le_self ((a - b) * (10 * a ^ 2 + 19 * a * b + b ^ 2) *
    precision) (3 * a * (a ^ 2 + 6 * a * b + 3 * b ^ 2))
  unfold rise
  rw [← mul_assoc ((a : ℝ) - b)]
  exact_mod_cast h₃

lemma fall_le (ha : 0 < a) (h : a ≤ b) :
    -(fall a b : ℝ) ≤ precision * (log a - log b) := by
  have hb := ha.trans_le h
  have h₁ : (0 : ℝ) < a := by exact_mod_cast ha
  have h₂ : (0 : ℝ) < b := by exact_mod_cast hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (logOffset h₁ h₂) precision_pos.le)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), neg_mul, ← neg_sub (b : ℝ), neg_mul,
    mul_neg, neg_le_neg_iff, mul_comm (precision : ℝ)]
  have h₃ : (b - a) * (10 * a ^ 2 + 19 * a * b + b ^ 2) * precision ≤ fall a b *
    (3 * a * (a ^ 2 + 6 * a * b + 3 * b ^ 2)) :=
    ((Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)).le
  exact_mod_cast h₃

lemma stair_le (n : ℕ) :
    (stair n : ℝ) ≤ precision * (log (128 + n) - log 128) := by
  induction n with
  | zero => simp [stair]
  | succ n ih =>
    have h := rise_le (a := 129 + n) (b := 128 + n) (by omega) (by omega)
    push_cast at h
    rw [stair, Nat.cast_add, Nat.cast_succ, show 128 + (n + 1 : ℝ) = 129 + n by ring]
    linarith only [h, ih]

lemma descent_le (n : ℕ) :
    -(descent n : ℝ) ≤ precision * (log 128 - log (128 + n)) := by
  induction n with
  | zero => simp [descent]
  | succ n ih =>
    have h := fall_le (a := 128 + n) (b := 129 + n) (by omega) (by omega)
    push_cast at h
    rw [descent, Nat.cast_add, Nat.cast_succ, show 128 + (n + 1 : ℝ) = 129 + n by ring]
    linarith only [h, ih]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem checked :
    (∀ m ∈ List.range 384, get m = stair m) ∧ loTwo = stair 128 ∧ hiTwo = descent 128 := by
  decide +kernel

lemma longer_le (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    ((longer a b i j).gain : ℝ) - (longer a b i j).loss ≤ precision * (log a - log b) := by
  let u := (256 * a) <<< j
  let v := b <<< i
  let t := u / v
  have hv : 0 < v := by unfold v; rw [Nat.shiftLeft_eq]; positivity
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simp only [longer]
  split
  next h =>
    change 128 ≤ t ∧ t < 512 at h
    rw [checked.1 (t - 128) (List.mem_range.mpr (by omega)), checked.2.1, checked.2.2]
    replace h := h.1
    have ht : 0 < t := by omega
    have h₀ := rise_le (a := u) (b := v * t) (by positivity) (Nat.mul_div_le u v)
    have h₁ := stair_le (t - 128)
    rw [Nat.cast_sub h, Nat.cast_ofNat, show 128 + ((t : ℝ) - 128) = t by ring] at h₁
    have e : log (128 + (↑(128 : ℕ) : ℝ)) = log 128 + log 2 := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num
    have h₂ := mul_le_mul_of_nonneg_left (stair_le 128) (Nat.cast_nonneg (α := ℝ) i)
    have h₃ := mul_le_mul_of_nonneg_left (descent_le 128) (Nat.cast_nonneg (α := ℝ) (j + 1))
    rw [e] at h₂ h₃
    have a₁ : log u = log 128 + log 2 + log a + j * log 2 := by
      simp only [u, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) ha'.ne', log_pow,
        show log 256 = log 128 + log 2 by norm_num at e; exact e]
    have a₂ : log (↑(v * t) : ℝ) = log b + i * log 2 + log t := by
      rw [Nat.cast_mul, log_mul (by exact_mod_cast hv.ne') (by exact_mod_cast ht.ne')]
      simp only [v, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [log_mul hb'.ne' (by positivity), log_pow]
    rw [a₁, a₂] at h₀
    change (↑(stair (t - 128) + rise u (v * t) + i * stair 128) : ℝ) - ↑((j + 1) * descent 128) ≤ _
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h₃ ⊢
    linarith only [h₀, h₁, h₂, h₃]
  · rw [Nat.cast_zero, Nat.cast_mul, zero_sub, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ precision_pos.le
    linarith only [log_nonneg (show (1 : ℝ) ≤ a by exact_mod_cast ha), log_le_sub_one_of_pos hb']

theorem ratio_le (ha : 0 < a) (hb : 0 < b) :
    ((ratio a b).gain : ℝ) - (ratio a b).loss ≤ precision * (log a - log b) := by
  unfold ratio
  split
  · next h => simp [h]
  split
  next h =>
    split
    · rw [Nat.cast_zero, zero_sub]; exact fall_le ha h.le
    · exact longer_le ha hb _ _
  next h =>
    split
    · rw [Nat.cast_zero, sub_zero]; exact rise_le hb (by omega)
    · exact longer_le ha hb _ _

end Shannon.Flower.Stream
