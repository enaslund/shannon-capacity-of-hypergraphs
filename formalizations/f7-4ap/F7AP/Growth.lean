module

public import F7AP.Determinant

/-!
# The strict and exact lower bounds

Every entry of A(x) has nonnegative coefficients and degree at most six.
Consequently an upper-branch determinant bound at a positive x becomes
strict at every larger argument. This gives the rational result directly.
The quadratic formula then identifies the unique positive crossing.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
local notation "θ" => capacity4 P74
local notation "q" => (5.158206247714531362619060397353 : ℝ)
variable {x y t z : ℝ} {M N : Mat}

private lemma block_scale (ht : 1 < t) (x : ℝ) (j : ℕ) (a b : Fin 2) :
    f7Block j (t * x) a b ≤ t^2 * f7Block j x a b := by
  simp only [f7Block, Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm (t^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := one_le_pow₀ ht.le (n := 2)
  have k := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)
  fin_cases a <;> fin_cases b <;> simp <;> linarith only [h, k, ht, le_abs_self t]

private lemma mul_scale {U V : Mat} (p : Positive V) (r : Positive M) (hx : 0 < x)
    (a : ∀ i j, U i j ≤ x * M i j) (b : ∀ i j, V i j ≤ y * N i j) (i j : Fin 2) :
    (U * V) i j ≤ (x * y) * (M * N) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_mul_mul_comm]
  exact mul_le_mul (a i k) (b k j) (p k j).le (mul_pos hx (r i k)).le

lemma period_scale (hx : 0 < x) (ht : 1 < t) (i j : Fin 2) :
    f7Period (t * x) i j < t^238 * f7Period x i j := by
  have hp := one_pos.trans ht
  have s := block_scale ht x 3
  have p := block_pos 3 (mul_pos hp hx)
  have k := mul_scale p (block_pos 3 hx) (by positivity) s s
  have a := mul_scale (Positive.mul p p) (block_pos 2 hx) (by positivity)
    (block_scale ht x 2) k i j
  have b := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ ht (by decide : 6 < 238))
    (period_pos hx i j)
  rw [show t^2 * (t^2 * t^2) = t^6 by ring] at a
  apply lt_of_le_of_lt _ b
  simpa only [f7Period, pow_two] using a

/-- Increasing the variable forces a strict determinant inequality. -/
lemma advance (hx : 0 < x) (h : Bound (f7Period x) (x^238)) (lt : x < y) :
    f7Period y 0 1 * f7Period y 1 0 <
      (y^238 - f7Period y 0 0) * (y^238 - f7Period y 1 1) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 1 < t ∧ y = t * x :=
    ⟨y / x, (one_lt_div hx).mpr lt, (div_mul_cancel₀ y hx.ne').symm⟩
  have k := pow_pos (one_pos.trans ht) 238
  have p := period_scale hx ht
  have d (i : Fin 2) : t^238 * (x^238 - f7Period x i i) < (t * x)^238 - f7Period (t * x) i i := by
    rw [mul_pow, mul_sub]
    exact sub_lt_sub_left (p i i) _
  have a := mul_lt_mul_of_pos (p 0 1) (p 1 0)
    (period_pos (mul_pos (one_pos.trans ht) hx) _ _) (mul_pos k (period_pos hx _ _))
  rw [mul_mul_mul_comm (t^238)] at a
  have b := a.trans_le (mul_le_mul_of_nonneg_left h.2.2 (mul_pos k k).le)
  rw [mul_mul_mul_comm (t^238)] at b
  exact b.trans_le (mul_le_mul (d 0).le (d 1).le (mul_pos k (sub_pos.mpr h.2.1)).le
    ((mul_pos k (sub_pos.mpr h.1)).trans (d 0)).le)

/-- This proof uses only the two determinant signs and the scaling inequality. -/
theorem record : q < θ := by
  rcases lt_trichotomy q θ with h | h | h
  · exact h
  · have d := determinant
    rw [← h] at d
    exact False.elim (numerical.2.2.not_ge d.2.2)
  exact False.elim (numerical.2.2.not_ge (advance pos determinant h).le)

/-- The larger characteristic root is above both diagonal entries
and gives equality in the determinant test. -/
lemma characteristic (p : Positive M) :
    Bound M (radius2 M) ∧
    (radius2 M - M 0 0) * (radius2 M - M 1 1) = M 0 1 * M 1 0 := by
  have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (p 0 1)) (p 1 0)
  have e : (radius2 M - M 0 0) * (radius2 M - M 1 1) = M 0 1 * M 1 0 := by
    unfold radius2
    linarith only [Real.sq_sqrt (add_nonneg (sq_nonneg (M 0 0 - M 1 1)) h.le)]
  refine ⟨⟨?_, ?_, e.ge⟩, e⟩
  · unfold radius2
    linarith only [Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right ((M 0 0 - M 1 1)^2) h)]
  · have a : (M 1 1 - M 0 0)^2 < (M 0 0 - M 1 1)^2 + 4 * M 0 1 * M 1 0 := by
      rw [sub_sq_comm (M 1 1)]
      exact lt_add_of_pos_right _ h
    unfold radius2
    linarith only [Real.lt_sqrt_of_sq_lt a]

lemma radius_le (p : Positive M) : radius2 M ≤ z ↔ Bound M z := by
  obtain ⟨⟨a, d, _⟩, eq⟩ := characteristic p
  constructor
  · intro h
    refine ⟨a.trans_le h, d.trans_le h, eq.ge.trans ?_⟩
    exact mul_le_mul (sub_le_sub h le_rfl) (sub_le_sub h le_rfl)
      (sub_pos.mpr d).le (sub_pos.mpr (a.trans_le h)).le
  · rintro ⟨u, v, w⟩
    by_contra! h
    exact w.not_gt ((mul_lt_mul_of_pos (sub_lt_sub_right h _) (sub_lt_sub_right h _)
      (sub_pos.mpr u) (sub_pos.mpr d)).trans_eq eq)

theorem matrix_bound : radius2 (f7Period θ) ≤ θ^238 :=
  (radius_le (period_pos pos)).mpr determinant

private lemma unique_le (hx : 0 < x) (hy : 0 < y)
    (a : x^238 = radius2 (f7Period x)) (b : y^238 = radius2 (f7Period y)) : y ≤ x := by
  by_contra! lt
  have k := advance hx ((radius_le (period_pos hx)).mp a.ge) lt
  rw [b, (characteristic (period_pos hy)).2] at k
  exact lt_irrefl _ k

private lemma continuous_period (i j : Fin 2) : Continuous (fun x => f7Period x i j) := by
  have c (n : ℕ) (a b : Fin 2) : Continuous (fun x => f7Block n x a b) := by
    fin_cases a <;> fin_cases b <;> simp [f7Block] <;> fun_prop
  simp only [f7Period, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop

theorem exact_bound :
    ∃ r : ℝ, 0 < r ∧ r^238 = radius2 (f7Period r) ∧
      (∀ x : ℝ, 0 < x → x^238 = radius2 (f7Period x) → x = r) ∧ q < r ∧ r ≤ θ := by
  have hq : 0 < q := by norm_num
  have start : q^238 < radius2 (f7Period q) := by
    by_contra! h
    exact numerical.2.2.not_ge ((radius_le (period_pos hq)).mp h).2.2
  have c : Continuous (fun x => x^238 - radius2 (f7Period x)) := by
    have p := continuous_period
    unfold radius2
    fun_prop
  obtain ⟨r, ⟨l, u⟩, e⟩ := intermediate_value_Icc record.le c.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr start.le, sub_nonneg.mpr matrix_bound⟩)
  have hr := hq.trans_le l
  have er := sub_eq_zero.mp e
  refine ⟨r, hr, er, fun x hx ex => le_antisymm (unique_le hr hx er ex) (unique_le hx hr ex er),
    l.lt_of_ne ?_, u⟩
  rintro rfl
  exact start.ne er

end Shannon.Seven
