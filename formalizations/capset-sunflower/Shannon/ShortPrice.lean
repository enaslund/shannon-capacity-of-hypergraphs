module

public import Shannon.AxialPrices
public import Shannon.ReturnFour

@[expose] public section

/-!
# Prices for the finite recurrence

We compute the binomial sums at probabilities 1/2, 1/4 and 1/8.
A missing term contributes zero. Discarding very small coefficients
and stopping after a chosen number of terms are both valid because
all contributions are nonnegative.
-/

namespace Shannon.Axial.ShortPrice
open Tensor Target Tangent Layer.Active Layer.Active.Short

def constant (i j : ℕ) : Option Price :=
  let c := Price.fixed i j
  if 3 ≤ c.ref then some c else .none

def add : Option Price → Option Price → Option Price
  | some x, some y => some (x + y)
  | some x, .none => some x
  | .none, y => y

def times (x : Price) (p : Option Price) := p.map (x * ·)

variable {M : Market} {b : Book} {x : Price} {p r : Option Price} {v w : ℝ}

private def Good (M : Market) (b : Book) (p : Option Price) (v : ℝ) :=
  0 ≤ v ∧ ∀ x, p = some x → M.Valid b x v

private lemma Good.add (h : Good M b p v) (l : Good M b r w) :
    Good M b (add p r) (v + w) := by
  refine ⟨add_nonneg h.1 l.1, ?_⟩
  rintro z e
  cases p <;> cases r <;> simp only [add, Option.some.injEq] at e
  · contradiction
  · exact (l.2 _ (congrArg some e)).mono (le_add_of_nonneg_left h.1)
  · exact (h.2 _ (congrArg some e)).mono (le_add_of_nonneg_right l.1)
  · subst z; exact (h.2 _ rfl).add (l.2 _ rfl)

private lemma Good.times (h : Good M b p v) (l : M.Valid b x w) :
    Good M b (times x p) (w * v) := by
  refine ⟨mul_nonneg l.pos.le h.1, ?_⟩
  rintro z e
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp e
  exact l.mul (h.2 _ ha)

private lemma good_fixed (M : Market) (b : Book) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    Good M b (constant i j) ((i : ℝ) / j) := by
  refine ⟨by positivity, fun x e => ?_⟩
  dsimp only [constant] at e
  split at e
  · rename_i h
    cases e
    exact M.fixed b (by by_contra! e; simp [Nat.eq_zero_of_le_zero e, Price.fixed] at h) hj
  · contradiction

variable (M b)

/-- A factorial quotient makes the binomial coefficient cheap to reduce. -/
def term (a n i : ℕ) :=
  constant (n.descFactorial i / i.factorial * a ^ (n - i)) ((a + 1) ^ n)

def value (b : Book) (i : ℕ) := if i = 0 then N 1 else b.direct (shortKey i)

def dot (b : Book) (a n : ℕ) : ℕ → Option Price
  | 0 => .none
  | i + 1 => add (dot b a n i) (times (value b i) (term a n i))

private lemma value_ok (i : ℕ) : M.Valid b (value b i) (point M.V i) := by
  unfold value
  split
  · subst i
    rw [Short.zero]
    exact M.one b
  · rw [← M.short]
    exact M.toPanel.direct _ _

private lemma dot_ok (a n m : ℕ) :
    Good M b (dot b a n m)
      ((∑ i ∈ Finset.range m, (n.choose i : ℝ) * (a : ℝ) ^ (n - i) * point M.V i) /
        (a + 1 : ℝ) ^ n) := by
  induction m with
  | zero => simp [Good, dot]
  | succ m ih =>
    have e := good_fixed M b (n.choose m * a ^ (n - m))
      (by positivity : 0 < (a + 1) ^ n)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at e
    rw [Finset.sum_range_succ, add_div, dot, term, ← Nat.choose_eq_descFactorial_div_factorial]
    rw [show (n.choose m : ℝ) * (a : ℝ) ^ (n - m) * point M.V m / (a + 1 : ℝ) ^ n =
      point M.V m * (n.choose m * (a : ℝ) ^ (n - m) / (a + 1 : ℝ) ^ n) by ring]
    exact ih.add (e.times (value_ok M b m))

private lemma truncated_ok (n : ℕ) :
    Good M b (dot b 1 n n) (bin n (Chart.less (point M.V) n)) := by
  rw [first, mean, numerator, Finset.sum_range_succ]
  have h : (∑ i ∈ Finset.range n, (n.choose i : ℝ) * (↑(1 : ℕ) : ℝ) ^ (n - i) *
      Chart.less (point M.V) n i) =
       ∑ i ∈ Finset.range n, (n.choose i : ℝ) * (↑(1 : ℕ) : ℝ) ^ (n - i) * point M.V i :=
    Finset.sum_congr rfl fun i hi => by simp [Chart.less, Finset.mem_range.mp hi]
  rw [h, show Chart.less (point M.V) n n = 0 by simp [Chart.less], mul_zero, add_zero]
  exact dot_ok M b 1 n n

def short (b : Book) (n j : ℕ) :=
  if n = 2 then
    support b j (Price.fixed 15 28 + b.direct 3 * Price.fixed 1 21) (Price.fixed 9 28) *
      b.inverse (shortKey n)
  else match dot b 1 n n with
  | .none => N 1
  | some t => support b j (N 1) t * Price.fixed (2 ^ n) (2 ^ (n + 1) - 1) *
      b.inverse (shortKey n)

lemma short_ok (n j : ℕ) : M.Valid b (short b n j) 1 := by
  have g := M.toPanel.inverse b (shortKey n)
  rw [M.short] at g
  unfold short
  by_cases e : n = 2
  · subst n
    rw [ite_eq_left rfl]
    have h := (((M.rational b 15 28).add ((M.gamma b).mul (M.rational b 1 21))).support
      (M.rational b 9 28) j)
    have a := h.mono (v := Orbit.value M.V) (by
      unfold Orbit.value
      norm_num [div_eq_mul_inv])
    exact ((a.mono (Short.orbit M.V M.hΓ)).mul g).mono
      (mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le (by norm_num) (Short.lower M.V 2)))).le
  rw [ite_eq_right e]
  split
  · exact M.one b
  · rename_i h
    have seed := (M.one b).support ((truncated_ok M b n).2 _ h) j
    have f := M.fixed b (by positivity : 0 < 2 ^ n)
      (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.succ_ne_zero n)))
    rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := n + 1)),
      Nat.cast_pow, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, pow_succ (2 : ℝ) n] at f
    apply ((seed.mul f).mul g).mono
    rw [← (Short.choice M.V n).resolve_right fun h => e h.1]
    have hp : 0 < point M.V n := lt_of_lt_of_le (by norm_num) (lower M.V n)
    have hn : 0 < (2 : ℝ) ^ n * 2 - 1 := by
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
    rw [← div_eq_mul_inv, div_le_one hp, ← mul_div_assoc, div_le_iff₀ hn]
    exact le_of_eq (by field_simp)

def partialMean (b : Book) (a n m : ℕ) := dot b a n (min (n + 1) m)

private lemma mean_ok (a n m : ℕ) :
    Good M b (partialMean b a n m) (mean a n (point M.V)) := by
  have h := dot_ok M b a n (min (n + 1) m)
  have e : (∑ i ∈ Finset.range (min (n + 1) m),
      (n.choose i : ℝ) * (a : ℝ) ^ (n - i) * point M.V i) ≤ numerator a n (point M.V) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _))
      fun i _ _ => mul_nonneg (by positivity) (le_trans (by norm_num) (lower M.V i))
  have le := div_le_div_of_nonneg_right e (by positivity : (0 : ℝ) ≤ (a + 1 : ℝ) ^ n)
  exact ⟨h.1.trans le, fun x hx => (h.2 x hx).mono le⟩

def average (b : Book) (n m : ℕ) :=
  add (times (Price.fixed 582 625) (partialMean b 3 n m))
    (times (Price.fixed 43 625) (partialMean b 7 n m))

lemma average_ok {n m : ℕ} (h : average b n m = some x) :
    M.Valid b x (effective M.V n) := by
  have z := ((mean_ok M b 3 n m).times (M.rational b 582 625)).add
    ((mean_ok M b 7 n m).times (M.rational b 43 625))
  rw [effective_eq]
  simpa using z.2 x h

end Shannon.Axial.ShortPrice
