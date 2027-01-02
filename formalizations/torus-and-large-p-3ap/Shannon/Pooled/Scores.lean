module

public import Shannon.Pooled.Charge

@[expose] public section

/-!
# The two score recurrences

After k letters we multiply payments by u^k, where u is an upper
bound for twice the interval price. For the middle we track the
shortfall from u^k. A negative remaining budget gives immediate
success and hence zero shortfall.
-/

namespace Shannon.Probe.Pooled
noncomputable section
open MeasureTheory Set Alphabet Jet

def initial (b : Bool) : Jet ℝ := fun n x =>
  if (if b then 0 ≤ x else 0 < x) then x^n / (n.factorial : ℝ) else 0

lemma initial_valid (b : Bool) : Valid (initial b) := by
  have ha (n) : anchor (0:ℝ) n (flat 1) = flat 1 n := by
    suffices h : ∀ (m : ℕ), anchor (0:ℝ) n (fun j => flat 1 (m+j)) = flat 1 (m+n) by
      simpa using h 0
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro m
      rw [anchor,show flat (1:ℝ) (m+1) 0 = 0 by simp [flat],
          show flat (0:ℝ) = 0 by ext; simp [flat],sub_zero]
      convert ih (m+1) using 1
      · congr 1; ext i; simp [prim,show m+(i+1) = m+1+i by omega]
      congr 1
      omega
  rw [show initial b = above (!b) 0 (flat 1) by
    ext n x; cases b <;> simp [initial,above,ha,flat]]
  exact (Valid.constant _).over _ _

namespace Rule
variable (R : Rule)

def scores (u : ℝ) (b : Bool) : ℕ → Jet ℝ
  | 0 => initial b
  | k+1 => fun n x =>
      (if b then u^k*(u-1)*initial b n x else 0) + R.window b (scores u b k) n x

lemma scores_valid (u b k) : Valid (R.scores u b k) := by
  induction k with
  | zero => exact initial_valid b
  | succ k ih =>
    have h := R.valid ih b
    cases b
    · simpa only [scores,Bool.false_eq_true,ite_false,zero_add] using h
    exact ((initial_valid true).mul (u^k*(u-1))).add h

lemma negative (u b k) {x} (hx : x < 0) : R.scores u b k 0 x = 0 := by
  suffices h : ∀ n, ∀ t < 0, R.scores u b k n t = 0 from h 0 x hx
  have h₀ (n) {t : ℝ} (ht : t < 0) : initial b n t = 0 := by
    cases b <;> simp [initial,not_le.mpr ht,not_lt.mpr ht.le]
  induction k with
  | zero => exact fun n _ ht => h₀ n ht
  | succ k ih =>
    intro n t ht
    simp [scores,R.nonpos ih b n ht,h₀ n ht]

lemma vanish (u b k) : ∀ n : ℕ, ∀ x ≤ 0, R.scores u b k (n+1) x = 0 := by
  have h₀ (n : ℕ) {x : ℝ} (hx : x ≤ 0) : initial b (n+1) x = 0 := by
    obtain ht|rfl := hx.lt_or_eq
    · cases b <;> simp [initial,not_le.mpr ht,not_lt.mpr ht.le]
    simp [initial]
  have hl : 0 ≤ R.l := mul_nonneg R.hh.le (sub_nonneg.mpr
    ((div_le_one R.wp).mpr R.hw))
  induction k with
  | zero => exact fun n _ hx => h₀ n hx
  | succ k ih =>
    intro n x hx
    simp [scores,h₀ n hx,window,ih n x hx,ih _ _ hx,
      ih _ _ (show x-R.l ≤ 0 by linarith),ih _ _ (show x-R.h ≤ 0 by linarith [R.hh])]

lemma at_zero (u b k) : R.scores u b k 1 0 = 0 := R.vanish u b k 0 0 le_rfl

end Rule

end
end Shannon.Probe.Pooled
