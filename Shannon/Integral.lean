module

public import Mathlib

@[expose] public section

/-!
# Eliminating a binary profile

The hypotheses are inequalities between *values*, with no assumptions of
smoothness. The derivative and integral formulas are proved below. We use the
two prices `y = h + p*x` and `w = x - y` so that each extends regularly to
the endpoint needed in the fundamental theorem of calculus.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace Shannon

/-- The two one-sided bounds on the prices, in bits. -/
def leftBound (p : ℝ) : ℝ := -Real.log (1 - p) / Real.log 2

def rightBound (p : ℝ) : ℝ := Real.log p / Real.log 2

/-- Derivative of the base-two log odds in the open unit interval. -/
def density (p : ℝ) : ℝ := 1 / (p * (1 - p) * Real.log 2)

/-- Support and increment inequalities for the two prices. The unused
endpoint values `y 1` and `w 0` can be arbitrary. -/
structure BinaryProfile where
  y : ℝ → ℝ
  w : ℝ → ℝ
  y_zero : y 0 = 0
  w_one : w 1 = 0
  left : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q < 1 →
    0 ≤ y q - y p ∧ y q - y p ≤ leftBound q - leftBound p
  right : ∀ p q : ℝ, 0 < p → p ≤ q → q ≤ 1 →
    0 ≤ w q - w p ∧ w q - w p ≤ rightBound q - rightBound p
  support : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1,
    y p - p * (y p + w p) ≤ y q - p * (y q + w q)

private lemma ac_of_increment {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      0 ≤ f v - f u ∧ f v - f u ≤ g v - g u) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rw [uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  have bound : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
      dist (f t) (f r) ≤ dist (g t) (g r) := by
    intro r hr t ht hrt
    have ⟨hne, hle⟩ := hf r hr t ht hrt
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg hne]
    exact hle.trans (le_abs_self _)
  refine le_trans ?_ (hK.dist_le_mul u hu v hv)
  rcases le_total v u with h | h
  · exact bound v hv u hu h
  · rw [dist_comm, dist_comm (g u)]
    exact bound u hu v hv h

namespace BinaryProfile

variable (P : BinaryProfile)

def x (v : ℝ) : ℝ := P.y v + P.w v

def h (v : ℝ) : ℝ := P.y v - v * P.x v

lemma left_ac {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AbsolutelyContinuousOnInterval P.y 0 p := by
  apply ac_of_increment (g := leftBound) hp.1.le
  · apply ContDiffOn.div_const
    apply ContDiffOn.neg
    apply (contDiffOn_const.sub contDiffOn_id).log
    exact fun _ h ↦ (sub_pos.mpr (h.2.trans_lt hp.2)).ne'
  · exact fun u hu v hv huv ↦ P.left u v hu.1 huv (hv.2.trans_lt hp.2)

lemma right_ac {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    AbsolutelyContinuousOnInterval P.w p 1 := by
  apply ac_of_increment (g := rightBound) hp.2.le
  · apply ContDiffOn.div_const
    apply contDiffOn_id.log
    exact fun _ h ↦ (hp.1.trans_le h.1).ne'
  · exact fun u hu v hv huv ↦ P.right u v (hp.1.trans_le hu.1) huv hv.2

private lemma nonneg {f : ℝ → ℝ} {v : ℝ} (hf : MonotoneOn f (Ioo 0 1))
    (hv : v ∈ Ioo (0 : ℝ) 1) : 0 ≤ deriv f v := by
  rw [← derivWithin_of_isOpen isOpen_Ioo hv]
  exact hf.derivWithin_nonneg

/-- At differentiability points the support touches at its minimum.
The two complementary increment bounds then control the sum of derivatives. -/
theorem ae_formulas :
    ∀ᵐ v : ℝ, v ∈ Ioo (0 : ℝ) 1 →
      deriv P.y v = v * deriv P.x v ∧ deriv P.w v = (1 - v) * deriv P.x v ∧
      0 ≤ deriv P.x v ∧ deriv P.x v ≤ density v := by
  have hy : MonotoneOn P.y (Ioo 0 1) := fun u hu v hv h ↦
    sub_nonneg.mp (P.left u v hu.1.le h hv.2).1
  have hw : MonotoneOn P.w (Ioo 0 1) := fun u hu v hv h ↦
    sub_nonneg.mp (P.right u v hu.1 h hv.2.le).1
  have hdiff : MonotoneOn (fun t ↦ leftBound t + rightBound t - P.x t) (Ioo 0 1) := by
    intro u hu v hv h
    unfold x
    linarith [(P.left u v hu.1.le h hv.2).2, (P.right u v hu.1 h hv.2.le).2]
  filter_upwards [hy.ae_differentiableWithinAt_of_mem,
    hw.ae_differentiableWithinAt_of_mem] with v hy' hw' hv
  have hn := isOpen_Ioo.mem_nhds hv
  have dy := ((hy' hv).differentiableAt hn).hasDerivAt
  have dw := ((hw' hv).differentiableAt hn).hasDerivAt
  have dx : HasDerivAt P.x (deriv P.y v + deriv P.w v) v := dy.add dw
  have hmin : IsLocalMin (fun t ↦ P.y t - v * P.x t) v :=
    Filter.eventually_of_mem hn (P.support v hv)
  have hzero := hmin.hasDerivAt_eq_zero (dy.sub (dx.const_mul v))
  refine ⟨by rw [dx.deriv]; linarith, by rw [dx.deriv]; linarith,
    nonneg (show MonotoneOn P.x (Ioo 0 1) from hy.add hw) hv, ?_⟩
  have hv0 := hv.1.ne'
  have hv1 := (sub_pos.mpr hv.2).ne'
  have dl := (((hasDerivAt_id' v).const_sub 1).log hv1).neg.div_const (Real.log 2)
  have dr := ((hasDerivAt_id' v).log hv0).div_const (Real.log 2)
  have hlim : HasDerivAt (fun t ↦ leftBound t + rightBound t) (density v) v := by
    convert (dl.add dr) using 1 <;> try rfl
    unfold density
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    ring
  have hle := nonneg hdiff hv
  change 0 ≤ deriv ((fun t ↦ leftBound t + rightBound t) - P.x) v at hle
  rw [(hlim.sub dx).deriv] at hle
  rw [dx.deriv]
  exact sub_nonneg.mp hle

private lemma weighted_ftc {f u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (heq : ∀ᵐ v : ℝ, v ∈ Ioo a b → deriv f v = u v * deriv P.x v) :
    Integrable (fun v ↦ (Ioo a b).indicator u v * deriv P.x v) ∧
    (∫ v, (Ioo a b).indicator u v * deriv P.x v) = f b - f a := by
  have hed := (ae_restrict_iff' measurableSet_Ioo).mpr heq
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hac.intervalIntegrable_deriv
  simp_rw [← Set.indicator_mul_left]
  constructor
  · exact IntegrableOn.integrable_indicator (hi.congr hed) measurableSet_Ioo
  · rw [integral_indicator measurableSet_Ioo, ← integral_congr_ae hed,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      hac.integral_deriv_eq_sub]

/-- Integrating from the left recovers the price of the input. -/
theorem left_integral {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun v ↦ (Ioo 0 p).indicator (fun z ↦ z) v * deriv P.x v) ∧
    (∫ v, (Ioo 0 p).indicator (fun z ↦ z) v * deriv P.x v) = P.y p := by
  have e := P.weighted_ftc (u := fun z ↦ z) hp.1.le (P.left_ac hp)
  rw [P.y_zero, sub_zero] at e
  apply e
  filter_upwards [P.ae_formulas] with v hv h
  exact (hv ⟨h.1, h.2.trans hp.2⟩).1

/-- Integrating from the right recovers the complementary price. -/
theorem right_integral {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun v ↦ (Ioo p 1).indicator (fun z ↦ 1-z) v * deriv P.x v) ∧
    (∫ v, (Ioo p 1).indicator (fun z ↦ 1-z) v * deriv P.x v) = -P.w p := by
  have e := P.weighted_ftc (u := fun z ↦ 1-z) hp.2.le (P.right_ac hp)
  rw [P.w_one, zero_sub] at e
  apply e
  filter_upwards [P.ae_formulas] with v hv h
  exact (hv ⟨hp.1.trans h.1, h.2⟩).2.1

end BinaryProfile

/-- Kernel for one summand a h(p) + b x(p), taken as zero at p. -/
def kernel (p a b v : ℝ) : ℝ :=
  ((1 - p) * a + b) * (Ioo 0 p).indicator (fun z ↦ z) v +
    (p * a - b) * (Ioo p 1).indicator (fun z ↦ 1-z) v

private lemma kernel_expand (p a b : ℝ) (f : ℝ → ℝ) :
    (fun v ↦ kernel p a b v * f v) =
      fun v ↦ ((1 - p) * a + b) * ((Ioo 0 p).indicator (fun z ↦ z) v * f v) +
        (p * a - b) * ((Ioo p 1).indicator (fun z ↦ 1-z) v * f v) := by
  funext v
  rw [kernel, add_mul, mul_assoc, mul_assoc]

theorem BinaryProfile.kernel_identity (P : BinaryProfile) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    Integrable (fun v ↦ kernel p a b v * deriv P.x v) ∧
    (∫ v, kernel p a b v * deriv P.x v) = a * P.h p + b * P.x p := by
  obtain ⟨il, el⟩ := P.left_integral hp
  obtain ⟨ir, er⟩ := P.right_integral hp
  rw [kernel_expand]
  refine ⟨(il.const_mul _).add (ir.const_mul _), ?_⟩
  rw [integral_add (il.const_mul _) (ir.const_mul _), integral_const_mul,
    integral_const_mul, el, er, h, x]
  ring

/-- Each half of the kernel cancels a singularity of the density. -/
lemma kernel_density_integrable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    Integrable (fun v ↦ kernel p a b v * density v) := by
  have log2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have left : IntegrableOn (fun v ↦ v * density v) (Ioo 0 p) := by
    have hc : ContinuousOn (fun v ↦ 1 / ((1-v) * Real.log 2)) (Icc 0 p) := by
      exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).mul
        continuousOn_const) (fun _ h ↦ mul_ne_zero (sub_pos.mpr (h.2.trans_lt hp.2)).ne' log2)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mpr
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    intro v h
    simp only [density]
    rw [← mul_div_assoc, mul_assoc v, mul_div_mul_left _ _ h.1.ne']
  have right : IntegrableOn (fun v ↦ (1-v) * density v) (Ioo p 1) := by
    have hc : ContinuousOn (fun v ↦ 1 / (v * Real.log 2)) (Icc p 1) :=
      continuousOn_const.div (continuousOn_id.mul continuousOn_const)
        (fun _ h ↦ mul_ne_zero (hp.1.trans_le h.1).ne' log2)
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mpr
      (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    intro v h
    simp only [density]
    rw [← mul_div_assoc, mul_comm v, mul_assoc (1-v),
      mul_div_mul_left _ _ (sub_pos.mpr h.2).ne']
  rw [kernel_expand]
  simp_rw [← Set.indicator_mul_left]
  exact ((left.integrable_indicator measurableSet_Ioo).const_mul _).add
    ((right.integrable_indicator measurableSet_Ioo).const_mul _)

variable {ι : Type*} [Fintype ι]

/-- The piecewise affine kernel for the whole grid. -/
def residual (p a b : ι → ℝ) (v : ℝ) : ℝ :=
  ∑ i, kernel (p i) (a i) (b i) v

/-- On (0,1) each side can be accumulated by a single ordered sweep. -/
lemma residual_eq (p a b : ι → ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    residual p a b v =
      (1-v) * (∑ i with p i < v, (p i * a i - b i)) +
        v * (∑ i with v < p i, ((1-p i) * a i + b i)) := by
  rw [residual, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernel, Set.indicator, mem_Ioo, hv.1, hv.2, and_true, true_and]
  split_ifs <;> ring

private lemma residual_outside {p a b : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {v : ℝ} (hv : v ∉ Ioo (0 : ℝ) 1) : residual p a b v = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h₁ : v ∉ Ioo 0 (p i) := fun h ↦ hv ⟨h.1, h.2.trans (hp i).2⟩
  have h₂ : v ∉ Ioo (p i) 1 := fun h ↦ hv ⟨(hp i).1.trans h.1, h.2⟩
  simp [kernel, h₁, h₂]

private lemma integral_residual {p a b : ι → ℝ} (f : ℝ → ℝ)
    (h : ∀ i, Integrable (fun v ↦ kernel (p i) (a i) (b i) v * f v)) :
    Integrable (fun v ↦ residual p a b v * f v) ∧
    (∫ v, residual p a b v * f v) =
      ∑ i, ∫ v, kernel (p i) (a i) (b i) v * f v := by
  simp_rw [residual, Finset.sum_mul]
  exact ⟨integrable_finsetSum _ (fun i _ ↦ h i), integral_finsetSum _ (fun i _ ↦ h i)⟩

private lemma clipped_integrable {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (a b : ι → ℝ) :
    Integrable (fun v ↦ min 0 (residual p a b v) * density v) := by
  have hl := (integral_residual density
    (fun i ↦ kernel_density_integrable (hp i) (a i) (b i))).1
  refine (integrable_zero _ _ _ |>.inf hl).congr (Eventually.of_forall fun v ↦ ?_)
  change min 0 (residual p a b v * density v) = min 0 (residual p a b v) * density v
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · have hd : 0 ≤ density v := by
      have := hv.1
      have := sub_pos.mpr hv.2
      unfold density
      positivity
    rw [min_mul_of_nonneg _ _ hd, zero_mul]
  · simp [residual_outside hp hv]

/-- Clipping after summation is essential. The bound is on the whole
combination, even when individual rows have large profile coefficients. -/
theorem BinaryProfile.integral_lower (P : BinaryProfile) {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (a b : ι → ℝ) :
    (∫ v, min 0 (residual p a b v) * density v) ≤
      ∑ i, (a i * P.h (p i) + b i * P.x (p i)) := by
  have e := fun i ↦ P.kernel_identity (hp i) (a i) (b i)
  obtain ⟨hi,he⟩ := integral_residual (deriv P.x) (fun i ↦ (e i).1)
  have hm := clipped_integrable hp a b
  have same : (∫ v, residual p a b v * deriv P.x v) =
      ∑ i, (a i * P.h (p i) + b i * P.x (p i)) :=
    he.trans (Finset.sum_congr rfl (fun i _ ↦ (e i).2))
  rw [← same]
  apply integral_mono_ae hm hi
  filter_upwards [P.ae_formulas] with v h
  by_cases hv : v ∈ Ioo (0 : ℝ) 1
  · obtain ⟨hd,hu⟩ := (h hv).2.2
    exact (mul_le_mul_of_nonpos_left hu (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hd)
  · simp [residual_outside hp hv]

/-- In the interior the two support inequalities and the two relative
entropy inequalities imply the one-sided bounds on each price. -/
private lemma price_increments (p q : ℝ) (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (dy dx dl dr : ℝ)
    (s₁ : p * dx ≤ dy) (s₂ : dy ≤ q * dx)
    (e₁ : dy - p * dx ≤ (1-p)*dl - p*dr)
    (e₂ : q * dx - dy ≤ q*dr - (1-q)*dl) :
    (0 ≤ dy ∧ dy ≤ dl) ∧ (0 ≤ dx - dy ∧ dx - dy ≤ dr) := by
  have h₀ : 0 ≤ dx := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hpq)
    linarith
  have h₁ : dx ≤ dl + dr := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hpq)
    linarith
  refine ⟨⟨(mul_nonneg hp.le h₀).trans s₁, ?_⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h₁ hp.le]
  · linarith [mul_nonneg (sub_nonneg.mpr hq.le) h₀]
  · linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq.le)]

/-- Input for the integral theorem in the notation of the profile lemma.
The logarithms are to base two. `comparison` is the relative entropy
lower bound and the supporting-line upper bound, for all pairs. -/
structure ProfileInequalities (h x : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  one : h 1 = 0
  price : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ h p + p*x p ∧ h p + p*x p ≤ leftBound p
  complement : ∀ p ∈ Ioo (0 : ℝ) 1,
    rightBound p ≤ x p - (h p + p*x p) ∧ x p - (h p + p*x p) ≤ 0
  comparison : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1,
    let D := q * (rightBound q - rightBound p) + (1-q) * (leftBound p - leftBound q);
    -D ≤ h q - h p + (q-p) * x p ∧ h q - h p + (q-p) * x p ≤ 0

namespace ProfileInequalities

variable {h x : ℝ → ℝ} (H : ProfileInequalities h x)
include H in
private lemma increments {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    let dy := (h q + q*x q) - (h p + p*x p)
    (0 ≤ dy ∧ dy ≤ leftBound q - leftBound p) ∧
    (0 ≤ x q - x p - dy ∧ x q - x p - dy ≤ rightBound q - rightBound p) := by
  have hpi : p ∈ Ioo (0 : ℝ) 1 := ⟨hp, hpq.trans hq⟩
  have hqi : q ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans hpq, hq⟩
  obtain ⟨e₁,s₁⟩ := H.comparison p hpi q hqi
  obtain ⟨e₂,s₂⟩ := H.comparison q hqi p hpi
  apply price_increments p q hp hpq hq <;> linarith

/-- No differentiability hypotheses are needed to form a binary profile. -/
def profile : BinaryProfile where
  y p := h p + p*x p
  w p := x p - (h p + p*x p)
  y_zero := by simp [H.zero]
  w_one := by simp [H.one]
  left p q hp hpq hq := by
    rcases hpq.eq_or_lt with rfl | hlt
    · simp
    rcases hp.eq_or_lt with rfl | hp'
    · simpa [H.zero, leftBound] using H.price q ⟨hlt,hq⟩
    · exact (H.increments hp' hlt hq).1
  right p q hp hpq hq := by
    rcases hpq.eq_or_lt with rfl | hlt
    · simp
    rcases hq.eq_or_lt with rfl | hq'
    · have h₁ : rightBound 1 = 0 := by simp [rightBound]
      obtain ⟨hl,hr⟩ := H.complement p ⟨hp,hlt⟩
      constructor <;> linarith [H.one]
    · obtain ⟨hl,hr⟩ := (H.increments hp hlt hq').2
      constructor <;> linarith
  support p hp q hq := by
    linarith [(H.comparison q hq p hp).2]

include H in
/-- The common residual estimate, directly from value comparisons. -/
theorem integral_lower {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (a b : ι → ℝ) :
    (∫ v, min 0 (residual p a b v) * density v) ≤
      ∑ i, (a i * h (p i) + b i * x (p i)) := by
  have hx : H.profile.x = x := by
    ext v
    simp [profile, BinaryProfile.x]
  have hh : H.profile.h = h := by
    ext v
    rw [BinaryProfile.h, hx]
    simp [profile]
  simpa only [hx,hh] using H.profile.integral_lower hp a b

end ProfileInequalities


/-! ### Evaluating a partition into intervals of constant sign -/

/-- The affine residual between two consecutive frequencies. -/
def line (L H v : ℝ) := (1-v) * L + v * H

/-- Data needed to check a single interval. Splitting at a zero of the
affine function ensures that both endpoints have the same weak sign. -/
structure Cell (p a b : ι → ℝ) (l r L H : ℝ) : Prop where
  start : 0 ≤ l
  ordered : l < r
  stop : r ≤ 1
  gap : ∀ i, p i ≤ l ∨ r ≤ p i
  left : L = ∑ i with p i ≤ l, (p i * a i - b i)
  right : H = ∑ i with r ≤ p i, ((1-p i) * a i + b i)
  sign : (line L H l ≤ 0 ∧ line L H r ≤ 0) ∨ (0 ≤ line L H l ∧ 0 ≤ line L H r)

/-- Integrated contribution of a single cell, with base-two logarithms.
At an endpoint singularity the multiplying coefficient is zero. -/
def contribution (l r L H : ℝ) : ℝ :=
  if line L H l ≤ 0 ∧ line L H r ≤ 0 then
    L * rightBound (r/l) + H * rightBound ((1-l)/(1-r))
  else 0

namespace Cell

variable {p a b : ι → ℝ} {l r L H : ℝ} (C : Cell p a b l r L H)

include C in
lemma on_interval {v : ℝ} (hv : v ∈ Ioo l r) : residual p a b v = line L H v := by
  have h₀ : v ∈ Ioo (0 : ℝ) 1 := ⟨C.start.trans_lt hv.1, hv.2.trans_le C.stop⟩
  have hl : ∀ i, p i < v ↔ p i ≤ l := by
    intro i
    exact ⟨fun h ↦ (C.gap i).resolve_right (h.trans hv.2).not_ge,
      fun h ↦ h.trans_lt hv.1⟩
  have hr : ∀ i, v < p i ↔ r ≤ p i := by
    intro i
    exact ⟨fun h ↦ (C.gap i).resolve_left (hv.1.trans h).not_ge,
      fun h ↦ hv.2.trans_le h⟩
  rw [residual_eq _ _ _ h₀, line, C.left, C.right]
  simp_rw [hl,hr]

private lemma line_interpolate (v : ℝ) :
    line L H v * (r-l) = line L H l * (r-v) + line L H r * (v-l) := by
  unfold line
  ring

include C in
lemma integral (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    (∫ v in l..r, min 0 (residual p a b v) * density v) = contribution l r L H := by
  have hl : l = 0 → L = 0 := by
    intro h
    rw [C.left]
    apply Finset.sum_eq_zero
    intro i hi
    exact ((hp i).1.not_ge ((Finset.mem_filter.mp hi).2.trans_eq h)).elim
  have hr : r = 1 → H = 0 := by
    intro h
    rw [C.right]
    apply Finset.sum_eq_zero
    intro i hi
    exact ((hp i).2.not_ge (h.symm.trans_le (Finset.mem_filter.mp hi).2)).elim
  have hI : IntervalIntegrable _ volume l r := (clipped_integrable hp a b).intervalIntegrable
  have h₀ := C.start.trans_lt C.ordered
  have h₁ := C.ordered.trans_le C.stop
  rw [contribution]
  split
  next hneg =>
    have cl : ContinuousOn (fun v ↦ L * rightBound v) (Icc l r) := by
      rcases C.start.eq_or_lt with h | h
      · simp [hl h.symm,continuousOn_const]
      · exact continuousOn_const.mul (((continuousOn_id.log
          (fun _ hv ↦ (h.trans_le hv.1).ne')).div_const _))
    have cr : ContinuousOn (fun v ↦ H * leftBound v) (Icc l r) := by
      rcases C.stop.eq_or_lt with h | h
      · simp [hr h,continuousOn_const]
      · exact continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).log
          (fun _ hv ↦ (sub_pos.mpr (hv.2.trans_lt h)).ne')).neg.div_const _)
    have dl : L * (rightBound r - rightBound l) = L * rightBound (r/l) := by
      rcases C.start.eq_or_lt with h | h
      · simp [hl h.symm]
      · rw [rightBound, rightBound, rightBound, Real.log_div h₀.ne' h.ne', sub_div]
    have dr : H * (leftBound r - leftBound l) = H * rightBound ((1-l)/(1-r)) := by
      rcases C.stop.eq_or_lt with h | h
      · simp [hr h]
      · rw [leftBound, leftBound, rightBound,
          Real.log_div (sub_pos.mpr h₁).ne' (sub_pos.mpr h).ne']
        ring
    have d : ∀ v ∈ Ioo l r, HasDerivAt (fun t ↦ L * rightBound t + H * leftBound t)
        (min 0 (residual p a b v) * density v) v := by
      intro v hv
      have hv₀ := C.start.trans_lt hv.1
      have hv₁ := sub_pos.mpr (hv.2.trans_le C.stop)
      have hval : line L H v ≤ 0 := by
        apply nonpos_of_mul_nonpos_left _ (sub_pos.mpr C.ordered)
        rw [line_interpolate v]
        exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.1 (sub_nonneg.mpr hv.2.le))
          (mul_nonpos_of_nonpos_of_nonneg hneg.2 (sub_nonneg.mpr hv.1.le))
      rw [C.on_interval hv, min_eq_right hval]
      have d₁ := (((hasDerivAt_id' v).log hv₀.ne').div_const (Real.log 2)).const_mul L
      have d₂ := ((((hasDerivAt_id' v).const_sub 1).log hv₁.ne').neg.div_const
        (Real.log 2)).const_mul H
      convert d₁.add d₂ using 1 <;> try rfl
      unfold line density
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le C.ordered.le
      (show ContinuousOn (fun t ↦ L * rightBound t + H * leftBound t) _ from cl.add cr) d hI,
      ← dl, ← dr]
    ring
  next h =>
    have hpos := C.sign.resolve_left h
    rw [intervalIntegral.integral_of_le C.ordered.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have hval : 0 ≤ line L H v := by
      apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr C.ordered)
      rw [line_interpolate v]
      exact add_nonneg (mul_nonneg hpos.1 (sub_nonneg.mpr hv.2.le))
        (mul_nonneg hpos.2 (sub_nonneg.mpr hv.1.le))
    rw [C.on_interval hv, min_eq_left hval, zero_mul]

end Cell

/-- An exact log expression for the integral in the common residual bound. -/
theorem sum_contributions {p a b : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    {cut L H : ℕ → ℝ} {n : ℕ} (start : cut 0 = 0) (stop : cut n = 1)
    (cells : ∀ k < n, Cell p a b (cut k) (cut (k+1)) (L k) (H k)) :
    (∑ k ∈ Finset.range n, contribution (cut k) (cut (k+1)) (L k) (H k)) =
      ∫ v, min 0 (residual p a b v) * density v := by
  have hi := clipped_integrable hp a b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := cut) (n := n)
    (fun _ _ ↦ hi.intervalIntegrable)
  rw [start, stop, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_integral_of_forall_compl_eq_zero
      (by intro v hv; simp [residual_outside hp hv])] at hsum
  exact (Finset.sum_congr rfl (fun k hk ↦
    ((cells k (Finset.mem_range.mp hk)).integral hp).symm)).trans hsum

end Shannon
