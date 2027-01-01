module

public import CompleteGraph.Asymptotics
public import CompleteGraph.Consequences
public import CompleteGraph.FiniteBase
public import CompleteGraph.LengthTwo
public import CompleteGraph.OrderWeights
public import CompleteGraph.Restart
public import CompleteGraph.Selected
public import CompleteGraph.Ternary

/-!
# Complete triple systems

The imports prove the statements in the independent challenge. Here the binary
recurrence and the weighted estimates are expressed directly in terms
of sums of word weights.
-/

public section
noncomputable section
namespace Shannon.Complete

/-- The secant through the unit-weight value can be iterated from two letters. -/
theorem geometric {n : ℕ} (hn : 2 ≤ n) :
    let q := capacity S2 - 1
    (∑ i ∈ Finset.range (n - 2), q ^ i) + 2 * q ^ (n - 2) ≤ k n := by
  let q := capacity S2 - 1
  have hq : 0 ≤ q := sub_nonneg.mpr ((one_le_F 1).trans_eq F_one)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [k_two]
  | succ m ih =>
    have h := F_secant zero_le_one (one_le_k (m + 2))
    rw [F_one, one_mul] at h
    rw [Nat.succ_add]
    refine le_trans ?_ (h.trans (F_step _))
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right ih hq]

/-- Any strict four-letter ceiling below this threshold transfers
to the binary sunflower problem. -/
theorem sunflower_of_four {q : ℝ} (hq : 0 ≤ q) (h : k 4 < 1 + q + 2 * q ^ 2) :
    capacity S2 < 1 + q := by
  have b := geometric (show 2 ≤ 4 by decide)
  norm_num [Finset.sum_range_succ] at b
  by_contra! u
  have d : q ≤ capacity S2 - 1 := by linarith only [u]
  nlinarith only [b, h, d, pow_le_pow_left₀ hq d 2]

theorem binary_step (n : ℕ) [NeZero n] : massCapacity S2 ![k n, 1] ≤ k (n + 1) :=
  (F_eq_mass (k_pos n).le).symm.trans_le (F_step n)

theorem binary_strict_step (n : ℕ) [NeZero n] :
    k n < massCapacity S2 ![k n, 1] ∧ massCapacity S2 ![k n, 1] ≤ k (n + 1) :=
  ⟨(binary_gain (k_pos n).le).mpr (k_lt_c₃ n), binary_step n⟩

theorem binary_six_step {x : ℝ} (hx : 0 < x) :
    10 * x^3 * massCapacity S2 ![x^3 / 10, 1] ≤ massCapacity S2 ![x, 1] ^ 6 := by
  rw [← F_eq_mass hx.le, ← F_eq_mass (by positivity : 0 ≤ x^3 / 10)]
  exact six_step hx

/-- The weighted binary input for the thirteen-word construction. -/
theorem binary_return : 1.6495596336947 < massCapacity S2 ![1.1071233554122, 1] :=
  feedback_return.trans_eq (F_eq_mass (by norm_num))

theorem binary_return_refined : 1.649559634484861 < massCapacity S2 ![1.1071233555974, 1] :=
  feedback_return_refined.trans_eq (F_eq_mass (by norm_num))

theorem four_of_mass {u t f : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hf : f ≤ massCapacity S2 ![u, 1]) (hr : u * (2*t + 4) ≤ 4*t)
    (hs : u * (t * (2*t + 1)) ≤ u * (2*t + 4) + 4*t * (f - 1)) :
    2*t + 1 ≤ k 4 ^ 2 :=
  four_of_binary hu ht (hf.trans_eq (F_eq_mass hu.le).symm) hr hs

theorem square_root_mass {n : ℕ} (hn : 3 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) :
    massCapacity (K n) w ≤ w (Fin.castLE hn 0).rev +
      2 * Real.sqrt ((∑ i, w i ^ 2) - w (Fin.castLE hn 0) ^ 2 - w (Fin.castLE hn 1) ^ 2) := by
  rw [← kWeighted_eq_mass hw]
  exact square_root_weighted hn w hw hs

theorem cube_root_mass {n : ℕ} (hn : 4 ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) (h : ∃ i, 0 < w i) :
    massCapacity (K n) w ^ 3 < 42.10676814 * ((∑ i, w i ^ 3) - w (Fin.castLE hn 0) ^ 3
      - 0.808176 * w (Fin.castLE hn 1) ^ 3 - 0.409142 * w (Fin.castLE hn 2) ^ 3) := by
  rw [← kWeighted_eq_mass hw]
  exact cube_root_weighted hn w hw hs h

theorem ordered_mass {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (σ τ : Equiv.Perm (Fin n)) :
    massCapacity (O n) (w ∘ σ) ≤ massCapacity (K n) w ∧
    massCapacity (K n) w ≤ (1 + 1 / (n : ℝ)) ^ n * massCapacity (O n) (w ∘ τ) := by
  rw [← kWeighted_eq_mass hw]
  exact ordered_comparison hn w hw σ τ

end Shannon.Complete
