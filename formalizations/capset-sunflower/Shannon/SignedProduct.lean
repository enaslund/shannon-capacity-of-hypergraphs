module

public import Shannon.MarkedSlope
public import Shannon.WaveBoard
public import Shannon.TagProduct

@[expose] public section

/-!
# Signed products and the slope at the endpoint

A center in either of two positions can be retained in one independent
fiber. Multiplying the two signed prices therefore pays for the sum of
the center weights. Subdivision then bounds every finite signed price
in terms of the common supporting slope at zero.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer

variable (V : Global cap)

private abbrev Pair := Fin 3 × Fin 3

private def cell : Fin 3 → Fin 2 → Pair :=
  ![![(0, 2), (1, 0)], ![(1, 1), (1, 1)], ![(2, 2), (2, 2)]]

private def cells (i : Fin 3) := Finset.univ.image (cell i)

private lemma crosses (i j k : Fin 3) (x y z : Pair)
    (hx : x ∈ cells i) (hy : y ∈ cells j) (hz : z ∈ cells k)
    (e : (times signed signed).H x y z) : signed.H i j k := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
  exact (show ∀ i j k u v w, (times signed signed).H (cell i u) (cell j v) (cell k w) →
    signed.H i j k by unfold times signed; dsimp only; unfold Ak; decide) i j k u v w e

private lemma center (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ cost V (times signed signed) (tensor ![a, 1, 1] ![b, 1, 1]) (cells 0) := by
  let f : Fin 2 → ↥(cells 0) := fun i => ⟨cell 0 i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have h : (independent (Fin 2)).price V ![a, b] ≤
      cost V (times signed signed) (tensor ![a, 1, 1] ![b, 1, 1]) (cells 0) := by
    refine Tags.map_price V ?_ f ?_ ?_
    · intro i
      apply mul_nonneg
      · generalize i.val.1 = j
        fin_cases j <;> simp [ha]
      · generalize i.val.2 = j
        fin_cases j <;> simp [hb]
    · intro i
      fin_cases i <;> simp [f, cell, tensor]
    · intro i j k _ _ _
      exact (show ∀ i j k, (times signed signed).H (cell 0 i) (cell 0 j) (cell 0 k) →
        i = j ∧ j = k by unfold times signed; dsimp only; unfold Ak; decide) i j k
  rw [independent_price _ _ (by intro i; fin_cases i <;> assumption)] at h
  simpa [Fin.sum_univ_two] using h

lemma signed_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A V (a + b) 1 1 ≤ A V a 1 1 * A V b 1 1 := by
  have h (c : ℝ) (hc : 0 ≤ c) (i : Fin 3) : 0 ≤ ![c, 1, 1] i := by
    fin_cases i <;> simp [hc]
  have g (i : Pair) : 0 ≤ tensor ![a, 1, 1] ![b, 1, 1] i := mul_nonneg (h _ ha _) (h _ hb _)
  unfold A
  rw [← Tags.product_price V (h _ ha) (h _ hb), ← cost_univ V (times signed signed)]
  refine quotient V _ _ _ _ cells _ g (fun _ => Finset.subset_univ _) crosses ?_
  intro i
  fin_cases i
  · exact center V _ _ ha hb
  · erw [show cells 1 = {(1, 1)} by decide, singleton_cost _ _ g]
    simp [tensor]
  · erw [show cells 2 = {(2, 2)} by decide, singleton_cost _ _ g]
    simp [tensor]

private lemma power (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    A V (n * a) 1 1 ≤ A V a 1 1 ^ n := by
  induction n with
  | zero => simpa using signed_endpoint V
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (signed_sum V (by positivity) ha).trans
      (mul_le_mul_of_nonneg_right ih (signed.nonneg V _))

private lemma normal {a h : ℝ} (hh : 0 < h) :
    A V a h h = h * A V (a / h) 1 1 := by
  rw [A, A, ← signed.scale V _ hh.le]
  congr 1
  funext i
  fin_cases i <;> simp
  exact (mul_div_cancel₀ _ hh.ne').symm

/-- Convexity at the endpoint bounds the cost of each small piece. -/
private lemma piece {a x d : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ a)
    (e : A V a 1 1 ≤ d * a + 1) : A V x 1 1 ≤ Real.exp (d * x) := by
  have m : a * A V x 1 1 ≤ x * A V a 1 1 + (a - x) * A V 0 1 1 := by
    rw [A, ← signed.scale V _ ha.le, A, A]
    apply signed.mix V _ _ hx (sub_nonneg.mpr h)
    · intro i; fin_cases i <;> simp
      exact (mul_comm _ _).le
    · intro i; fin_cases i <;> simp [ha.le]
    · intro i; fin_cases i <;> simp
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply le_of_mul_le_mul_left _ ha
  linarith only [m, mul_le_mul_of_nonneg_left e hx,
    mul_le_mul_of_nonneg_left (signed_endpoint V) (sub_nonneg.mpr h)]

private lemma slope_test {d : ℝ} (hd : rate V < d) :
    ∃ a > 0, A V a 1 1 ≤ d * a + 1 := by
  by_contra! e
  refine hd.not_ge (equalArms (W := V) ?_).le_rate
  intro a h ha hh
  rw [normal V hh]
  have g := mul_le_mul_of_nonneg_left (e (a / h) (div_pos ha hh)).le hh.le
  convert g using 1
  field_simp

theorem signed_exp {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    A V a h h ≤ h * Real.exp (rate V * (a / h)) := by
  rw [normal V hh]
  apply mul_le_mul_of_nonneg_left _ hh.le
  have t := div_pos ha hh
  apply (Real.log_le_iff_le_exp (show 0 < A V (a / h) 1 1 from
    zero_lt_one.trans_le (signed.lower V ![a / h, 1, 1] 1))).mp
  rw [← div_le_iff₀ t]
  refine le_of_forall_gt_imp_ge_of_dense fun d hd => ?_
  obtain ⟨x, hx, ex⟩ := slope_test V hd
  obtain ⟨n, hn⟩ := exists_nat_gt (a / h / x)
  have hn' : (0 : ℝ) < n := (div_pos t hx).trans hn
  have hl : a / h / n ≤ x := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ hx).mp hn).le)
  rw [div_le_iff₀ t, Real.log_le_iff_le_exp (show 0 < A V (a / h) 1 1 from
    zero_lt_one.trans_le (signed.lower V ![a / h, 1, 1] 1))]
  have s := (power V n (div_pos t hn').le).trans (pow_le_pow_left₀
    (signed.nonneg V _) (piece V hx (div_pos t hn').le hl ex) n)
  rwa [mul_div_cancel₀ _ hn'.ne', ← Real.exp_nat_mul, mul_left_comm,
    mul_div_cancel₀ _ hn'.ne'] at s

end Shannon.Axial.Wave
