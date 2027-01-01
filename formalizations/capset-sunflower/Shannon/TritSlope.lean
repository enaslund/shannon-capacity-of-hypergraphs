module

public import Shannon.WaveRank
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A supporting line at zero exceptional weight

In the rank comparison choose a small exceptional weight so the doubled
part, including the ternary charge, reaches a prescribed multiple of the
ordinary weight. Convexity extends the resulting chord bound to every larger
exceptional weight. Retaining the quadratic term of the exponential and
rounding the exponent up gives a family of supporting planes.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer

private lemma power_step {h k : ℝ} (hh : 0 < h) (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    (h + k * h / n + k * h / n * (k / n) / 2) ^ n ≤ Real.exp k * h ^ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show h + k * h / n + k * h / n * (k / n) / 2 = (1 + k / (n : ℝ) + (k / n) ^ 2 / 2) * h
    by ring, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀
    (by positivity) (Real.quadratic_le_exp_of_nonneg (x := k / n) (by positivity)) n).trans ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne']

private lemma extend {V : Global cap} {a b c t d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (htc : t ≤ c)
    (h : a + b + d * t ≤ K V a b t) : a + b + d * c ≤ K V a b c := by
  have hc := ht.trans_le htc
  have hp := div_pos ht hc
  have hu : 0 ≤ 1 - t / c := sub_nonneg.mpr ((div_le_one hc).mpr htc)
  have h' : K V a b t ≤ t / c * K V a b c + (1 - t / c) * K V a b 0 := by
    apply ternary.mix V _ _ hp.le hu
    · intro i
      fin_cases i <;> simp [div_mul_cancel₀ _ hc.ne'] <;> linarith
    · intro i
      fin_cases i <;> simp [ha, hb, hc.le]
    · intro i
      fin_cases i <;> simp [ha, hb]
  have hk := K_upper V a b 0 ha hb le_rfl
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add (t / c), ← mul_assoc, mul_right_comm (t / c) d, div_mul_cancel₀ _ hc.ne']
  linarith only [h, h', mul_le_mul_of_nonneg_left hk hu]

private theorem tangent {V : Global cap} {a b c d k e r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hc : 0 < c) (hd : 0 < d) (hk : 0 < k)
    (base : ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      (a + b) ^ n * (capacity C3 / 3 * S V (e *((n + 1 : ℕ) * t)) (a + b)) ≤ K V a b t ^ (n + 1))
    (cost : ∀ z, 0 < z → d * z = k * (a + b) →
      Real.exp k * (a + b) ≤ capacity C3 / 3 * S V (e * z) (a + b)) :
    (1 - r ^ 2 / 2) * (a + b) + (1 + r - r ^ 2 / (2 * k)) * d * c ≤ K V a b c := by
  let v := k * (a + b) / (d * c)
  let n := ⌊v⌋₊
  let m := n + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  let t := k * (a + b) / m / d
  have ht : 0 < t := by unfold t; positivity
  have htc : t ≤ c := by
    apply (div_le_iff₀ hd).mpr
    apply (div_le_iff₀ hm).mpr
    rw [mul_comm c, mul_comm _ (m : ℝ)]
    apply (div_le_iff₀ (mul_pos hd hc)).mp
    unfold m
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one v)
  have hm' : (m : ℝ) * (d * c) ≤ k * (a + b) + d * c := by
    have h := (le_div_iff₀ (mul_pos hd hc)).mp
      (Nat.floor_le (show 0 ≤ k * (a + b) / (d * c) by positivity))
    unfold m
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add h le_rfl
  refine le_trans ?_ (extend (V := V) (d := d * (1 + k / (m : ℝ) / 2)) ha hb ht htc ?_)
  · have km := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hm')
    have kn := mul_nonneg (sq_nonneg (r * m - k)) (mul_pos hd hc).le
    apply le_of_mul_le_mul_left _ (mul_pos hk hm)
    have kz := mul_nonneg km hm.le
    field_simp
    linarith only [kz, kn]
  have ht' : d * t = k * (a + b) / m := mul_div_cancel₀ _ hd.ne'
  apply le_of_pow_le_pow_left₀ (show m ≠ 0 by simp [m]) (ternary.nonneg V _)
  change (a + b + d * (1 + k / (m : ℝ) / 2) * t) ^ m ≤ _
  rw [mul_right_comm d, ht', mul_add, mul_one, ← add_assoc, mul_div_assoc']
  refine (power_step hab hk (Nat.succ_pos n)).trans (le_trans ?_ (base n t ht))
  rw [pow_succ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (cost (m * t) (mul_pos hm ht) ?_) (by positivity)
  rw [mul_left_comm, ht', mul_div_cancel₀ _ hm.ne']

def slope (e : ℝ) := capacity C3 * e / 8.154846

theorem tilted (r : ℝ) {V : Global cap} {q : ℝ} {u : Contact V}
    (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hc : 0 < c) :
    (1 - r ^ 2 / 2) * (a + b) + (1 + r - r ^ 2 / 2) *
      slope (retained (rate V) (score V q) u.v) * c ≤ K V a b c := by
  let e := retained (rate V) (score V q) u.v
  have he : 0 < e := retained_pos u hq hq'
  have hg : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hd : 0 < slope e := by unfold slope; positivity
  have aux : ∀ z, 0 < z → slope e * z = 1 * (a + b) →
      Real.exp 1 * (a + b) ≤ capacity C3 / 3 * S V (e * z) (a + b) := by
    intro z hz h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ordered.lower V ![e * z, a + b] 0)
      (by positivity))
    change _ ≤ capacity C3 / 3 * (e * z)
    unfold slope at h
    refine le_trans (mul_le_mul_of_nonneg_right
      (show Real.exp 1 ≤ 2.718282 by linarith [Real.exp_one_lt_d9]) hab.le) ?_
    apply le_of_eq
    linear_combination -2.718282 * h
  simpa only [e, mul_one] using tangent (r := r) ha hb hab hc hd one_pos
    (fun n _ ht => terminal hu hq hq' hp n ha hb hab ht) aux

private lemma exp_bound : Real.exp 0.94 ≤ 2.56 := by
  have h := Real.sum_le_exp_of_nonneg (x := 0.06) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  apply le_of_mul_le_mul_right _ (Real.exp_pos 0.06)
  rw [← Real.exp_add, show (0.94 : ℝ) + 0.06 = 1 by norm_num]
  linarith only [Real.exp_one_lt_d9, h]

def flatSlope {V : Global cap} (t : Contact V) (e : ℝ) :=
  capacity C3 * e / (7.68 * t.x) * (0.88 + capacity C3 / (128 * t.y))

private lemma estimate {V : Global cap} {t : Contact V} (ht : t.p = 0.94)
    {e z h : ℝ} (he : 0 < e) (hz : 0 < z) (hh : 0 < h) (hd : flatSlope t e * z = 0.94 * h) :
    Real.exp 0.94 * h ≤ capacity C3 / 3 * S V (e * z) h := by
  have hg : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  let A := capacity C3 * e / (7.68 * t.x) * z
  let b := capacity C3 / (128 * t.y)
  have hb : 0 < b := by have := t.yp; unfold b; positivity
  have E : A * (0.88 + b) = 0.94 * h := by
    unfold A b
    rw [mul_right_comm]
    exact hd
  have f : h ≤ 0.94 * A + b * h := by
    apply le_of_mul_le_mul_left _ (show 0 < 0.88 + b by positivity)
    linarith only [E, mul_nonneg (sq_nonneg (b - 0.06)) hh.le]
  refine (mul_le_mul exp_bound f hh.le (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.line (mul_pos he hz).le hh) (by positivity))
  rw [ht]
  exact le_of_eq (by unfold A b; ring)

theorem flat (r : ℝ) {V : Global cap} {q : ℝ} {u t : Contact V}
    (hu : u.p = 0.82) (ht : t.p = 0.94) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hc : 0 < c) :
    (1 - r ^ 2 / 2) * (a + b) + (1 + r - r ^ 2 / 1.88) *
      flatSlope t (retained (rate V) (score V q) u.v) * c ≤
      K V a b c := by
  let e := retained (rate V) (score V q) u.v
  have he : 0 < e := retained_pos u hq hq'
  have hg : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hd : 0 < flatSlope t e := by
    have := t.xp
    have := t.yp
    unfold flatSlope
    positivity
  rw [show (1.88 : ℝ) = 2 * 0.94 by norm_num]
  exact tangent ha hb hab hc hd (by norm_num : (0 : ℝ) < 0.94)
    (fun n _ ht => terminal hu hq hq' hp n ha hb hab ht)
    (fun _ hz h => estimate ht he hz hab h)

end Shannon.Axial.Wave
