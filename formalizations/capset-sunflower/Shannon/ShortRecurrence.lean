module

public import Shannon.ShortArms

@[expose] public section

/-!
# Binomial thinning of the outside axes

Write `bin n f` for the expectation of f after keeping each of n axes
with probability one half. Deleting the term with all axes present
subtracts exactly f(n)/2ⁿ.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators

namespace bin
variable {f g : ℕ → ℝ}

lemma mono (n : ℕ) (h : ∀ i ≤ n, f i ≤ g i) : bin n f ≤ bin n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bin, bin]
    exact div_le_div_of_nonneg_right (add_le_add (ih (fun i hi => h i (by omega)))
      (ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) fun i hi => h (i + 1) (by omega)))
      (by norm_num)

@[simp] lemma const (n : ℕ) (c : ℝ) : bin n (fun _ => c) = c := by
  induction n <;> simp [bin, *]

lemma add (n : ℕ) (f g : ℕ → ℝ) : bin n (fun i => f i + g i) = bin n f + bin n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [bin, bin, bin, ih f g, ih (fun i => f (i + 1)) (fun i => g (i + 1))]
    ring

lemma mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : bin n (fun i => c * f i) = c * bin n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bin, bin, ih f, ih (fun i => f (i + 1))]
    ring

lemma less_eq (n : ℕ) (f : ℕ → ℝ) : bin n (Chart.less f n) = bin n f - f n / 2 ^ n := by
  have eq : bin n f = bin n (fun i => Chart.less f n i + f n * ind (i = n)) := by
    refine congr fun i hi => ?_
    rcases hi.eq_or_lt with rfl | h <;> simp [Chart.less, ind, *, ne_of_lt]
  rw [add, mul, top] at eq
  rw [mul_one_div] at eq
  linarith

end bin

lemma bin.sub (n : ℕ) (f g : ℕ → ℝ) : bin n (fun i => f i - g i) = bin n f - bin n g := by
  simp only [sub_eq_add_neg, ← neg_one_mul (g _)]
  rw [bin.add, bin.mul, neg_one_mul]

lemma bin.decreasing {f : ℕ → ℝ} (h : Antitone f) : Antitone (fun n => bin n f) := by
  apply antitone_nat_of_succ_le
  intro n
  have e := bin.mono n (f := fun i => f (i + 1)) (g := f) fun i _ => h (Nat.le_succ i)
  change bin (n + 1) f ≤ bin n f
  rw [bin]
  linarith only [e]

end Shannon.Layer.Active

/-!
## Exact prices for shortened flags

For n outside axes the term with all axes present has weight 2⁻ⁿ.
Move that term to the left and divide by 2 − 2⁻ⁿ. This gives a
recurrence in strictly smaller lengths. At two axes we can also use
the 84 types in `Chart.Fits.orbit`, capped by the price at one axis
to preserve monotonicity. The resulting sequence decreases with n
because the increase in the truncated mean costs at most 2⁻⁽ⁿ⁺¹⁾
times the old price.
-/

namespace Shannon.Layer.Active.Short
open Tensor Target Flags Axial
variable (V : Global cap)

def point (n : ℕ) : ℝ :=
  let base := S V 1 (bin n fun i => if _ : i < n then point i else 0) / (2 - 1 / 2 ^ n)
  if _ : n = 2 then max base (min (point 1) (Orbit.value V)) else base
termination_by n
decreasing_by all_goals omega

def entry (n : ℕ) := bin n (point V)
def surplus (n : ℕ) := bin n (entry V) - entry V n

lemma divisor (n : ℕ) : 0 < (2 : ℝ) - 1 / 2 ^ n := by
  have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
  linarith [(div_le_one (by positivity : (0 : ℝ) < 2 ^ n)).mpr this]

lemma step (n : ℕ) :
    S V 1 (bin n (Chart.less (point V) n)) ≤ (2 - 1 / 2 ^ n) * point V n := by
  rw [← div_le_iff₀' (divisor n), point]
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma choice (n : ℕ) :
    (2 - 1 / 2 ^ n) * point V n = S V 1 (bin n (Chart.less (point V) n)) ∨
      n = 2 ∧ point V n ≤ point V 1 ∧ point V n ≤ Orbit.value V := by
  rw [point]
  split
  · rename_i e
    rcases max_choice (S V 1 (bin n (Chart.less (point V) n)) / (2 - 1 / 2 ^ n))
      (min (point V 1) (Orbit.value V)) with a | a
    · exact .inl ((congrArg ((2 - 1 / 2 ^ n : ℝ) * ·) a).trans (mul_div_cancel₀ _ (divisor n).ne'))
    · exact .inr ⟨e, a.le.trans (min_le_left _ _), a.le.trans (min_le_right _ _)⟩
  · left; rw [mul_div_cancel₀ _ (divisor n).ne']; rfl

lemma zero : point V 0 = 1 := by
  have e := (choice V 0).resolve_right (fun h => (by decide : 0 ≠ 2) h.1)
  norm_num [bin, Chart.less] at e
  rw [e]
  refine le_antisymm ?_ (ordered.lower V ![1, 0] 0)
  simpa [S, Fin.sum_univ_two] using
    ordered.upper V (w := ![(1 : ℝ), 0]) (by intro i; fin_cases i <;> norm_num)

lemma orbit (hΓ : capacity C3 ≤ 9 / 4) : Orbit.value V ≤ point V 2 := by
  have e : Orbit.value V ≤ point V 1 := by
    have h := step V 1
    norm_num [bin, Chart.less, zero] at h
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 3 / 2)
    refine le_trans (b := S V 1 (1 / 2)) ?_ (by linarith only [h])
    rw [Orbit.value, S, ← ordered.scale V _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    apply ordered.mono V
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
      linarith
  rw [point, dite_eq_left rfl]
  exact le_max_of_le_right (le_min e le_rfl)

lemma lower (n : ℕ) : 1 / 2 ≤ point V n := by
  apply le_of_mul_le_mul_left _ (divisor n)
  refine le_trans ?_ (step V n)
  have h : 1 ≤ S V 1 (bin n (Chart.less (point V) n)) :=
    ordered.lower V ![1, bin n (Chart.less (point V) n)] 0
  linarith [show (0 : ℝ) ≤ 1 / 2 ^ n by positivity]

lemma truncated (n : ℕ) : 0 ≤ bin n (Chart.less (point V) n) := by
  refine (bin.const n 0).symm.le.trans (bin.mono _ fun i _ => ?_)
  unfold Chart.less
  split
  · exact le_trans (by norm_num) (lower V i)
  · exact le_rfl

private lemma shift {a b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a ≤ b + d) : S V 1 a ≤ S V 1 b + d := by
  have e : S V 0 1 ≤ 1 := by
    simpa [Fin.sum_univ_two, S] using
      ordered.upper V (w := ![(0 : ℝ), 1]) (by intro i; fin_cases i <;> norm_num)
  apply le_trans (b := 1 * S V 1 b + d * S V 0 1)
  · apply ordered.mix V _ _ zero_le_one hd
    · intro i; fin_cases i <;> simp [h]
    · intro i; fin_cases i <;> simp [hb]
    · intro i; fin_cases i <;> simp
  · simpa using add_le_add (le_refl (S V 1 b)) (mul_le_of_le_one_right hd e)

lemma point_anti : Antitone (point V) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have d := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ (n + 1) by positivity)
      (le_trans (by norm_num) (lower V n))
    have e : bin (n + 1) (Chart.less (point V) (n + 1)) ≤
        bin n (Chart.less (point V) n) + 1 / 2 ^ (n + 1) * point V n := by
      have a := bin.mono n (f := fun i => Chart.less (point V) (n + 1) (i + 1))
        (g := Chart.less (point V) n) (by
          intro i hi
          rcases hi.eq_or_lt with rfl | h
          · simp [Chart.less]
          · simpa [Chart.less, h] using ih i h)
      have c : bin n (Chart.less (point V) (n + 1)) = entry V n :=
        bin.congr fun i hi => by simp [Chart.less, Nat.lt_succ_of_le hi]
      rw [bin, c]
      rw [bin.less_eq] at a ⊢
      unfold entry
      rw [pow_succ, div_mul_eq_div_div, div_mul_eq_mul_div, one_div, ← div_eq_inv_mul]
      linarith
    rcases choice V (n + 1) with a | ⟨a, b, _⟩
    case inr => simpa [show n = 1 by omega] using b
    apply le_of_mul_le_mul_left _ (divisor (n + 1))
    rw [a]
    refine (shift V (truncated V _) d e).trans ?_
    rw [pow_succ]
    exact (add_le_add (step V n) le_rfl).trans (le_of_eq (by ring))

lemma upper (n : ℕ) : point V n ≤ 1 :=
  (point_anti V (Nat.zero_le _)).trans (zero V).le

lemma entry_bounds (n : ℕ) : 1 / 2 ≤ entry V n ∧ entry V n ≤ 1 :=
  ⟨(bin.const n (1 / 2)).symm.le.trans (bin.mono _ fun i _ => lower V i),
    (bin.mono n (g := fun _ => 1) fun i _ => upper V i).trans (bin.const _ _).le⟩

lemma entry_anti : Antitone (entry V) := bin.decreasing (point_anti V)

lemma surplus_pos (n : ℕ) : 0 ≤ surplus V n :=
  sub_nonneg.mpr ((bin.const n (entry V n)).symm.le.trans
    (bin.mono n fun _ h => entry_anti V h))

theorem valid (E : Type) [AddCommGroup E] [Module F E] [Finite E] (n : ℕ) :
    Entry E (some n) V (entry V n) := by
  refine low_thin (z := point V) (fun k => ?_) n
  intro β G L s w f a hw
  obtain ⟨g, C, K, h, c, _⟩ := a k rfl
  simp only [LocalValue, keep, Finset.filter_true, Fintype.expect_const]
  refine h.points f g hw c ?_
  intro i
  rcases choice V i with e | ⟨e, _, b⟩
  · left; rw [← e, den, pow_succ]; exact le_of_eq (by ring)
  · exact .inr ⟨e, b⟩

/-- Give the extra thinning step weight 43/625. -/
def mix (k : ℕ) := entry V k + 43 / 625 * surplus V k
def effective (n : ℕ) := bin n (mix V)

lemma mix_eq (k : ℕ) : mix V k =
    582 / 625 * entry V k + 43 / 625 * bin k (entry V) := by
  unfold mix surplus
  ring

lemma mix_bounds (k : ℕ) : mix V k ∈ Set.Icc (0 : ℝ) 1 := by
  have a := entry_bounds V k
  have e : bin k (entry V) ≤ 1 :=
    (bin.mono k (g := fun _ => 1) fun i _ => (entry_bounds V i).2).trans (bin.const _ _).le
  constructor
  · unfold mix
    linarith [surplus_pos V k]
  · rw [mix_eq]
    linarith

lemma effective_bounds (n : ℕ) : effective V n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(bin.const n 0).symm.le.trans (bin.mono _ fun i _ => (mix_bounds V i).1),
    (bin.mono n (g := fun _ => 1) fun i _ => (mix_bounds V i).2).trans (bin.const _ _).le⟩

lemma effective_anti : Antitone (effective V) := by
  apply bin.decreasing
  intro i j h
  rw [mix_eq, mix_eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (entry_anti V h) (by norm_num))
    (mul_le_mul_of_nonneg_left (bin.decreasing (entry_anti V) h) (by norm_num))

end Shannon.Layer.Active.Short

/-!
## Repeated thinning

Keeping a fraction 1/(a+1) of the axes after a fair coin flip is
equivalent to keeping each with probability 1/(2a+2). Applying this
twice gives the two sets of integer coefficients in the certificate.
-/

namespace Shannon.Layer.Active.Short

open Finset Tensor

def numerator (a n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (a : ℝ) ^ (n - i) * f i

private lemma numerator_succ (a n : ℕ) (f : ℕ → ℝ) :
    numerator a (n + 1) f = a * numerator a n f + numerator a n (fun i => f (i + 1)) := by
  let s i := (n.choose i : ℝ) * (a : ℝ) ^ (n - i) * f i
  have h : numerator a n f = ∑ i ∈ range n, s (i + 1) + s 0 := by
    simpa [numerator, s] using sum_range_succ' s n
  have h' : ∑ i ∈ range (n + 1), s (i + 1) = ∑ i ∈ range n, s (i + 1) := by
    rw [sum_range_succ]
    simp [s]
  rw [h, ← h']
  unfold numerator
  rw [sum_range_succ', mul_add, mul_sum, add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have e : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ, s]
    rcases e.eq_or_lt with rfl | e
    · simp
    · rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]
      ring
  · simp [s, pow_succ]
    ring

def mean (a n : ℕ) (f : ℕ → ℝ) := numerator a n f / (a + 1 : ℝ) ^ n

@[simp] lemma mean_zero (a : ℕ) (f : ℕ → ℝ) : mean a 0 f = f 0 := by
  simp [mean, numerator]

lemma mean_succ (a n : ℕ) (f : ℕ → ℝ) :
    mean a (n + 1) f = (a * mean a n f + mean a n (fun i => f (i + 1))) / (a + 1 : ℝ) := by
  unfold mean
  rw [numerator_succ, pow_succ, div_mul_eq_div_div]
  ring

lemma first (n : ℕ) (f : ℕ → ℝ) : bin n f = mean 1 n f := by
  induction n generalizing f with
  | zero => simp [bin]
  | succ n ih =>
    rw [bin, mean_succ, ih f, ih (fun i => f (i + 1))]
    norm_num

lemma thin (a n : ℕ) (f : ℕ → ℝ) :
    bin n (fun i => mean a i f) = mean (2 * a + 1) n f := by
  induction n generalizing f with
  | zero => simp [bin]
  | succ n ih =>
    have h : (fun i => mean a (i + 1) f) = fun i =>
        ((a + 1 : ℝ)⁻¹) * (a * mean a i f + mean a i (fun j => f (j + 1))) := by
      funext i
      rw [mean_succ, div_eq_inv_mul]
    rw [bin, h, bin.mul, bin.add, bin.mul, ih f, ih (fun i => f (i + 1)), mean_succ]
    push_cast
    field_simp
    ring

theorem effective_eq (V : Global Target.cap) (n : ℕ) :
    effective V n = 582 / 625 * mean 3 n (point V) + 43 / 625 * mean 7 n (point V) := by
  have e : entry V = fun m => mean 1 m (point V) := funext fun m => first m _
  have h : (fun i => bin i (entry V)) = fun i => mean 3 i (point V) := by
    rw [e]
    exact funext fun i => thin 1 i _
  unfold effective
  rw [show mix V = _ from funext (mix_eq V)]
  rw [bin.add, bin.mul, bin.mul, h, e, thin, thin]

end Shannon.Layer.Active.Short
