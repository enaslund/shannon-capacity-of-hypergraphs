module

public import Shannon.Columns

@[expose] public section

/-!
# Rounding a weighted sum of packed coefficients

Two natural numbers encode the positive and negative coefficients, with
one base-2¹⁵² digit per variable. Addition and multiplication by a scalar
act directly on the integers. A mixing step uses weights with denominator
2⁷⁶ and extracts the high half of each digit. The bound on the digits
is checked before each extraction, and again at the final comparison.
-/

namespace Shannon.Tangent

def scale : ℕ := 10 ^ 20
def radius : ℕ := 30
/-- Space for at most 605 pairs from `AxialPoint`. -/
@[irreducible] def slots : ℕ := 2 * 605
def denom : ℕ := 2 ^ 76
def radix : ℕ := 2 ^ 152

def Bounded (x : ℕ → ℝ) := ∀ i, |x i| ≤ (radius : ℝ)

open Columns

abbrev residue := Columns.residue radix slots

def mask : ℕ → ℕ
  | 0 => 0
  | n + 1 => denom - 1 + radix * mask n

def weighted (a b x y : ℕ) := denom * a / (a + b) * x + denom * b / (a + b) * y

/-- For deep products the maximum of the two input bounds is too
loose. Apply the same weighted average to their digit bounds. -/
def combine (a b : ℕ) (p q : Columns) : Columns :=
  ⟨(weighted a b p.credit q.credit / denom) &&& mask slots,
   (weighted a b p.debit q.debit / denom) &&& mask slots, weighted a b p.bound q.bound / denom⟩

private theorem mask_digit (n : ℕ) :
    mask (n + 1) % radix = denom - 1 ∧ mask (n + 1) / radix = mask n := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide),
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide), zero_add]
  exact ⟨rfl, rfl⟩

/-- Extract the high half of each occupied digit. -/
private theorem high (n : ℕ) (f : Digits) (h : ∀ i < n, f i < radix) :
    (pack radix n f / denom) &&& mask n = pack radix n (fun i => f i / denom) := by
  induction n generalizing f with
  | zero => simp [mask, pack]
  | succ n ih =>
    have d := digit n (h 0 (Nat.zero_lt_succ _))
    have m := mask_digit n
    let p := pack radix (n + 1) f
    have lo : (p / denom &&& mask (n + 1)) % radix = f 0 / denom := by
      rw [show ∀ a b : ℕ, (a &&& b) % radix = a % radix &&& b % radix from
        fun _ _ => Nat.and_mod_two_pow, m.1]
      rw [show ∀ a : ℕ, a &&& (denom - 1) = a % denom from
        fun _ => Nat.and_two_pow_sub_one_eq_mod _ _]
      rw [Nat.mod_mod_of_dvd _ (by change denom ∣ denom * denom; exact dvd_mul_right _ _),
        ← Nat.mod_mul_right_div_self, show denom * denom = radix by decide]
      exact congrArg (· / denom) d.1
    have hi : (p / denom &&& mask (n + 1)) / radix =
        pack radix n (fun i => f (i + 1) / denom) := by
      rw [show ∀ a b : ℕ, (a &&& b) / radix = a / radix &&& b / radix from
        fun _ _ => Nat.and_div_two_pow, m.2, Nat.div_div_eq_div_mul, mul_comm denom,
        ← Nat.div_div_eq_div_mul]
      unfold p
      rw [d.2]
      exact ih _ (fun i hi => h (i + 1) (by omega))
    rw [← Nat.mod_add_div (p / denom &&& mask (n + 1)) radix, lo, hi,
      pack_step n (fun i => f i / denom)]

private theorem weighted_le {a b x y h : ℕ} (hx : x ≤ h) (hy : y ≤ h) :
    weighted a b x y ≤ denom * h := by
  unfold weighted
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)).trans ?_
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.div_add_div_le_add_div.trans
  rw [← mul_add]
  exact Nat.div_le_of_le_mul (by rw [mul_comm])

private theorem packed_average (a b : ℕ) {f g : Digits} {h : ℕ}
    (hf : ∀ i < slots, f i ≤ h) (hg : ∀ i < slots, g i ≤ h) (hh : h < denom) :
    weighted a b (pack radix slots f) (pack radix slots g) / denom &&& mask slots =
      pack radix slots (fun i => weighted a b (f i) (g i) / denom) := by
  unfold weighted
  rw [pack_times, pack_times, pack_add]
  apply high
  intro i hi
  exact (weighted_le (a := a) (b := b) (hf i hi) (hg i hi)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hh (by decide)).trans_eq (by decide))


noncomputable section

abbrev Meaning := Columns.Value radix slots

variable {x : ℕ → ℝ} {p q : Columns} {v w : ℝ}

private theorem round_bound {n : ℕ} (hn : 0 < n) (a : ℕ) :
    0 ≤ (a : ℝ) - n * (↑(a / n) : ℝ) ∧ (a : ℝ) - n * (↑(a / n) : ℝ) ≤ n := by
  have h : (n : ℝ) * ↑(a / n) ≤ a := by exact_mod_cast Nat.mul_div_le a n
  have h' : (a : ℝ) < n * ((↑(a / n) : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ a hn
  constructor <;> linarith

/-- Rounding two weights and then the output loses at most three units. -/
private lemma mix_error {a b i j : ℕ} (hab : 0 < a + b) (hi : i < denom) (hj : j < denom) :
    let r := (a : ℝ) * i + b * j - ((a : ℝ) + b) * ↑(weighted a b i j / denom)
    0 ≤ r ∧ r ≤ 3 * ((a : ℝ) + b) := by
  have d : (0 : ℝ) < denom := by exact_mod_cast (by decide : 0 < denom)
  have e₁ := round_bound hab (denom * a)
  have e₂ := round_bound hab (denom * b)
  have e₃ := round_bound (by decide : 0 < denom) (weighted a b i j)
  simp only [Nat.cast_add, Nat.cast_mul, weighted] at e₁ e₂ e₃
  have x : (i : ℝ) ≤ denom := by exact_mod_cast hi.le
  have y : (j : ℝ) ≤ denom := by exact_mod_cast hj.le
  dsimp only [weighted]
  constructor
  · apply le_of_mul_le_mul_left _ d
    linarith only [mul_nonneg e₁.1 (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg e₂.1 (Nat.cast_nonneg (α := ℝ) j),
      mul_nonneg (by positivity : 0 ≤ (a : ℝ) + b) e₃.1]
  · apply le_of_mul_le_mul_left _ d
    linarith only [mul_le_mul e₁.2 x (by positivity) (by positivity),
      mul_le_mul e₂.2 y (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left e₃.2 (by positivity : 0 ≤ (a : ℝ) + b)]

def allowance := 3 * radius * slots

variable (hx : Bounded x)

include hx in
lemma Meaning.combine (hp : Meaning x p v) (hq : Meaning x q w)
    (h : max p.bound q.bound < denom) {a b : ℕ} (hab : 0 < a + b) :
    ∃ z, Meaning x (combine a b p q) z ∧
      ((a : ℝ) + b) * (z - allowance) ≤ a * v + b * w := by
  obtain ⟨f, g, hf, hg, hp', rfl⟩ := hp
  obtain ⟨u, t, hu, ht, hq', rfl⟩ := hq
  let m := max p.bound q.bound
  have l (i) (hi : i < slots) : f i ≤ m ∧ g i ≤ m :=
    ⟨(hp' i hi).1.trans (le_max_left _ _), (hp' i hi).2.trans (le_max_left _ _)⟩
  have r (i) (hi : i < slots) : u i ≤ m ∧ t i ≤ m :=
    ⟨(hq' i hi).1.trans (le_max_right _ _), (hq' i hi).2.trans (le_max_right _ _)⟩
  let F (i) := weighted a b (f i) (u i) / denom
  let G (i) := weighted a b (g i) (t i) / denom
  refine ⟨dot x F G slots, ⟨F, G, ?_, ?_, ?_, rfl⟩, ?_⟩
  · simp only [Tangent.combine, hf, hu]
    exact packed_average _ _ (fun i hi => (l i hi).1) (fun i hi => (r i hi).1) h
  · simp only [Tangent.combine, hg, ht]
    exact packed_average _ _ (fun i hi => (l i hi).2) (fun i hi => (r i hi).2) h
  · intro i hi
    have hmono {u v : ℕ} (hu : u ≤ p.bound) (hv : v ≤ q.bound) :
        weighted a b u v / denom ≤ weighted a b p.bound q.bound / denom :=
      Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv))
    exact ⟨hmono (hp' i hi).1 (hq' i hi).1, hmono (hp' i hi).2 (hq' i hi).2⟩
  · have e : (allowance : ℝ) = ∑ _ ∈ Finset.range slots, (3 : ℝ) * radius := by
      simp [allowance, mul_comm]
    rw [e, dot, dot, dot, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have e₁ := mix_error hab ((l i hi).1.trans_lt h) ((r i hi).1.trans_lt h)
    have e₂ := mix_error hab ((l i hi).2.trans_lt h) ((r i hi).2.trans_lt h)
    have d : |((a : ℝ) * f i + b * u i - ((a : ℝ) + b) * F i) -
        ((a : ℝ) * g i + b * t i - ((a : ℝ) + b) * G i)| ≤ 3 * ((a : ℝ) + b) := by
      unfold F G
      rw [abs_le]
      constructor <;> linarith only [e₁.1, e₁.2, e₂.1, e₂.2]
    have k := (abs_mul _ (x i)).trans_le (mul_le_mul d (hx i) (abs_nonneg _)
      (mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
    linarith only [(abs_le.mp k).1]

end
end Shannon.Tangent
