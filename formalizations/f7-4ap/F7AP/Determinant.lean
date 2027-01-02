module

public import F7AP.Period

/-!
# From powers to the determinant

If a positive column grows strictly faster in both rows, it does so by
a common factor greater than the cost. The bound on every power rules
this out. When the determinant is negative, such a column can be found
just by choosing its slope in an open interval.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
local notation "θ" => capacity4 P74
variable {M N : Mat} {z x y : ℝ}

def Positive (M : Mat) := ∀ i j, 0 < M i j

lemma Positive.mul (a : Positive M) (b : Positive N) : Positive (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_pos (mul_pos (a _ _) (b _ _)) (mul_pos (a _ _) (b _ _))

lemma block_pos (j : ℕ) (h : 0 < x) : Positive (f7Block j x) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [f7Block] <;> positivity

lemma period_pos (h : 0 < x) : Positive (f7Period x) := by
  rw [f7Period, sq]
  exact Positive.mul (block_pos _ h) (Positive.mul (block_pos _ h) (block_pos _ h))

/-- An entrywise power bound excludes any strictly faster positive column. -/
lemma no_growth (hz : 0 < z)
    (bound : ∀ n : ℕ, ∀ i j, 0 ≤ (M^n) i j ∧ (M^n) i j ≤ z^n)
    (hx : 0 < x) (hy : 0 < y) (a : z * x < M 0 0 * x + M 0 1 * y)
    (b : z * y < M 1 0 * x + M 1 1 * y) : False := by
  let t := min ((M 0 0 * x + M 0 1 * y) / x) ((M 1 0 * x + M 1 1 * y) / y)
  have ht : z < t := lt_min ((lt_div_iff₀ hx).mpr a) ((lt_div_iff₀ hy).mpr b)
  have u : t * x ≤ M 0 0 * x + M 0 1 * y := (le_div_iff₀ hx).mp (min_le_left _ _)
  have v : t * y ≤ M 1 0 * x + M 1 1 * y := (le_div_iff₀ hy).mp (min_le_right _ _)
  have grow (n : ℕ) : t^n * x ≤ (M^n) 0 0 * x + (M^n) 0 1 * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have i := mul_le_mul_of_nonneg_left u (bound n 0 0).1
      have j := mul_le_mul_of_nonneg_left v (bound n 0 1).1
      linarith only [i, j, mul_le_mul_of_nonneg_left ih (hz.trans ht).le]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((x + y) / x) ((one_lt_div hz).mpr ht)
  rw [div_pow, div_lt_div_iff₀ hx (pow_pos hz _), add_mul, mul_comm x, mul_comm y] at hn
  exact hn.not_ge ((grow n).trans (add_le_add
    (mul_le_mul_of_nonneg_right (bound n 0 0).2 hx.le)
    (mul_le_mul_of_nonneg_right (bound n 0 1).2 hy.le)))

/-- The two strict diagonal bounds select the upper branch. -/
def Bound (M : Mat) (z : ℝ) : Prop :=
  M 0 0 < z ∧ M 1 1 < z ∧ M 0 1 * M 1 0 ≤ (z - M 0 0) * (z - M 1 1)

lemma bound_of_powers (p : Positive M) (hz : 0 < z)
    (bound : ∀ n : ℕ, ∀ i j, 0 ≤ (M^n) i j ∧ (M^n) i j ≤ z^n) : Bound M z := by
  have a : M 0 0 < z := by
    by_contra! h
    apply no_growth hz bound hz (p 1 0)
    · exact (mul_le_mul_of_nonneg_right h hz.le).trans_lt
        (lt_add_of_pos_right _ (mul_pos (p _ _) (p _ _)))
    · rw [mul_comm]; exact lt_add_of_pos_right _ (mul_pos (p _ _) (p _ _))
  have d : M 1 1 < z := by
    by_contra! h
    apply no_growth hz bound (p 0 1) hz
    · rw [mul_comm]; exact lt_add_of_pos_left _ (mul_pos (p _ _) (p _ _))
    · exact (mul_le_mul_of_nonneg_right h hz.le).trans_lt
        (lt_add_of_pos_left _ (mul_pos (p _ _) (p _ _)))
  refine ⟨a, d, ?_⟩
  by_contra! h
  have hd := sub_pos.mpr d
  have gap : (z - M 0 0) / M 0 1 < M 1 0 / (z - M 1 1) := by
    rwa [div_lt_div_iff₀ (p 0 1) hd, mul_comm (M 1 0)]
  obtain ⟨t, l, r⟩ := exists_between gap
  apply no_growth hz bound one_pos ((div_pos (sub_pos.mpr a) (p 0 1)).trans l)
  · rw [div_lt_iff₀ (p 0 1)] at l
    linarith only [l]
  · rw [lt_div_iff₀ hd] at r
    linarith only [r]

theorem determinant : Bound (f7Period θ) (θ^238) :=
  bound_of_powers (period_pos pos) (pow_pos pos _) fun n i j => by
    rw [← pow_mul]
    exact powers n i j

/-- The source decimal is treated as an exact rational. -/
theorem numerical :
    let q : ℝ := 5.158206247714531362619060397353
    let M := f7Period q
    let z := q^238
    M 0 0 < z ∧ M 1 1 < z ∧ (z - M 0 0) * (z - M 1 1) < M 0 1 * M 1 0 := by
  norm_num [f7Period, sq, f7Block, Matrix.mul_apply, Fin.sum_univ_two]

end Shannon.Seven
