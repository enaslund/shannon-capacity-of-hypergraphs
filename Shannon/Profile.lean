module

public import Shannon.Integral

@[expose] public section

/-!
# Binary profiles from a convex valuation

The only inputs are convexity of the section s(t) = S(t,1) and the
singleton and total weight bounds. For each interior frequency the
logarithmic price has a minimizer. Although s need not be differentiable,
the chord from the optimum to any competitor has a differentiable cost.
The one-sided derivative of this cost gives the ordinary support used
both for the endpoint tests and for the relative entropy comparison.
-/

noncomputable section

open Set Filter Topology

namespace Shannon

/-- The section of an ordered binary valuation at second weight one. -/
structure SunBounds (s : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) s
  lower : ∀ t, 0 ≤ t → max t 1 ≤ s t
  upper : ∀ t, 0 ≤ t → s t ≤ 1 + t

/-- A profile and its logarithmic minimizing ratios. Here rightBound
is the binary logarithm as in the integral calculation. -/
structure MinProfile (s h x : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  one : h 1 = 0
  exact_price : ∀ p ∈ Ioo (0 : ℝ) 1,
    rightBound (s (Real.exp (x p * Real.log 2))) = h p + p * x p
  minimum : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 < t →
    h p + p * rightBound t ≤ rightBound (s t)

variable {s h x : ℝ → ℝ}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    rightBound a ≤ rightBound b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) log_two_pos.le

private lemma log_exp_two (u : ℝ) : rightBound (Real.exp (u * Real.log 2)) = u := by
  rw [rightBound, Real.log_exp, mul_div_cancel_right₀ _ log_two_pos.ne']

namespace SunBounds

lemma pos (B : SunBounds s) {t : ℝ} (ht : 0 ≤ t) : 0 < s t :=
  zero_lt_one.trans_le ((le_max_right t 1).trans (B.lower t ht))

/-- It suffices to minimize in bits on [-1/p, 1/(1-p)].
Outside that interval the cost is at least one, attained or beaten at zero. -/
lemma minimizer (B : SunBounds s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ u, ∀ v, rightBound (s (Real.exp (u * Real.log 2))) - p * u ≤
      rightBound (s (Real.exp (v * Real.log 2))) - p * v := by
  let f := fun u : ℝ ↦ rightBound (s (Real.exp (u * Real.log 2))) - p * u
  have hs := B.convex.continuousOn_interior
  rw [interior_Ici] at hs
  have hc : Continuous (fun u : ℝ ↦ s (Real.exp (u * Real.log 2))) :=
    hs.comp_continuous (by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (u * Real.log 2)))
      (fun _ ↦ Real.exp_pos _)
  have hf : Continuous f :=
    ((hc.log (fun _ ↦ (B.pos (Real.exp_pos _).le).ne')).div_const _).sub
      (continuous_const.mul continuous_id)
  have hp₀ := hp.1
  have hp₁ := sub_pos.mpr hp.2
  have hz : (0:ℝ) ∈ Icc (-1/p) (1/(1-p)) :=
    ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) hp₀.le, by positivity⟩
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn ⟨0,hz⟩ hf.continuousOn
  have h₀ : f 0 ≤ 1 := by
    have h := log_mono (B.pos (show (0:ℝ) ≤ 1 by norm_num)) (B.upper 1 zero_le_one)
    simp only [show (1:ℝ) + 1 = 2 by norm_num] at h
    have h₂ : rightBound 2 = 1 := div_self log_two_pos.ne'
    simpa [f, h₂] using h
  refine ⟨u, fun v ↦ ?_⟩
  change f u ≤ f v
  by_cases hv : v ∈ Icc (-1/p) (1/(1-p))
  · exact hu hv
  refine (hu hz).trans (h₀.trans ?_)
  have h := B.lower _ (Real.exp_pos (v * Real.log 2)).le
  dsimp only [f]
  rcases not_and_or.mp hv with hl | hr
  · have l := log_mono zero_lt_one ((le_max_right _ _).trans h)
    have ho : rightBound 1 = 0 := by simp [rightBound]
    rw [ho] at l
    linarith [(lt_div_iff₀ hp₀).mp (lt_of_not_ge hl)]
  · have r := log_mono (Real.exp_pos _) ((le_max_left _ _).trans h)
    rw [log_exp_two] at r
    linarith [(div_lt_iff₀ hp₁).mp (lt_of_not_ge hr)]

theorem exists_minProfile (B : SunBounds s) : ∃ h x, MinProfile s h x := by
  classical
  choose! x hx using fun (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) ↦ B.minimizer hp
  let h := fun p : ℝ ↦ if p ∈ Ioo (0:ℝ) 1 then
      rightBound (s (Real.exp (x p * Real.log 2))) - p * x p else 0
  refine ⟨h, x, by simp [h], by simp [h], ?_, ?_⟩
  · intro p hp
    simp only [h, ite_eq_left hp, sub_add_cancel]
  · intro p hp t ht
    have hmin := hx p hp (rightBound t)
    have he : Real.exp (rightBound t * Real.log 2) = t := by
      rw [rightBound, div_mul_cancel₀ _ log_two_pos.ne', Real.exp_log ht]
    rw [he] at hmin
    simp only [h, ite_eq_left hp]
    exact (le_sub_iff_add_le.mp hmin)

end SunBounds

private def chord (a b r : ℝ) : ℝ := a + r * (b - a)

private lemma chord_zero (a b : ℝ) : chord a b 0 = a := by simp [chord]

private lemma log_chord_deriv {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun r ↦ rightBound (chord a b r))
      (((b-a) / a) / Real.log 2) 0 := by
  have hd : HasDerivAt (chord a b) (b-a) 0 := by
    unfold chord
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (b-a)).const_add a)
  simpa only [rightBound,chord_zero] using
    (hd.log (by rw [chord_zero]; exact ha.ne')).div_const (Real.log 2)

private lemma chord_nonneg {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, f 0 ≤ f r) : 0 ≤ d := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hd.hasDerivWithinAt)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hm r hr)) hr.1.le

namespace MinProfile

/-- The ordinary supporting line for all nonnegative competitors, including zero. -/
theorem support (M : MinProfile s h x) (B : SunBounds s) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    let t := Real.exp (x p * Real.log 2)
    p * s t * u / t + (1-p) * s t ≤ s u := by
  let t := Real.exp (x p * Real.log 2)
  have ht : 0 < t := Real.exp_pos _
  have hs := B.pos ht.le
  let f := fun r ↦ rightBound (chord (s t) (s u) r) - p * rightBound (chord t u r)
  have hf : f 0 = h p := by
    simp only [f,chord_zero,t,M.exact_price p hp,log_exp_two,add_sub_cancel_right]
  have hm : ∀ r ∈ Ioo (0:ℝ) 1, f 0 ≤ f r := by
    intro r hr
    have hv : 0 < chord t u r := by
      rw [chord,show t + r * (u-t) = (1-r)*t + r*u by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) ht) (mul_nonneg hr.1.le hu)
    have hc : s (chord t u r) ≤ chord (s t) (s u) r := by
      have he (a b : ℝ) : chord a b r = (1-r) • a + r • b := by
        simp only [chord,smul_eq_mul]
        ring
      rw [he,he]
      exact B.convex.2 (mem_Ici.mpr ht.le) (mem_Ici.mpr hu)
        (sub_pos.mpr hr.2).le hr.1.le (sub_add_cancel 1 r)
    rw [hf]
    exact le_sub_iff_add_le.mpr ((M.minimum p hp _ hv).trans (log_mono (B.pos hv.le) hc))
  have hd := chord_nonneg ((log_chord_deriv hs (s u)).sub
    ((log_chord_deriv ht u).const_mul p)) hm
  have l2 := log_two_pos
  field_simp at hd
  dsimp only
  change p * s t * u / t + (1-p) * s t ≤ s u
  rw [← le_sub_iff_add_le,div_le_iff₀ ht]
  linarith

/-- The intercept and slope of the supporting line cannot exceed one.
The second estimate tests a finite competitor if the slope exceeds one. -/
theorem endpoint_support (M : MinProfile s h x) (B : SunBounds s) {p : ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1) :
    let t := Real.exp (x p * Real.log 2)
    (1-p)*s t ≤ 1 ∧ p*s t ≤ t := by
  let t := Real.exp (x p * Real.log 2)
  have ht : 0 < t := Real.exp_pos _
  constructor
  · simpa using (M.support B hp (u := 0) le_rfl).trans (B.upper 0 le_rfl)
  · change p * s t ≤ t
    by_contra! hbad
    have hgap := sub_pos.mpr hbad
    let u := 2*t/(p*s t-t)
    have hu : 0 ≤ u := by unfold u; positivity
    have he : (p*s t-t)*u = 2*t := mul_div_cancel₀ _ hgap.ne'
    have hline : p*s t*u/t + (1-p)*s t ≤ 1+u := (M.support B hp hu).trans (B.upper u hu)
    have hi : p*s t*u/t = 2+u := by rw [div_eq_iff ht.ne']; linarith
    rw [hi] at hline
    linarith [mul_pos (sub_pos.mpr hp.2) (B.pos ht.le)]

end MinProfile

private lemma log_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightBound (a*b) = rightBound a + rightBound b := by
  rw [rightBound,rightBound,rightBound,Real.log_mul ha.ne' hb.ne',add_div]

private lemma log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightBound (a/b) = rightBound a - rightBound b := by
  rw [rightBound,rightBound,rightBound,Real.log_div ha.ne' hb.ne',sub_div]

private lemma left_as_log (p : ℝ) : leftBound p = -rightBound (1-p) := by
  rw [leftBound,rightBound,neg_div]

/-- Weighted AM-GM in bits, proved by the scalar bound log(t) ≤ t-1. -/
private lemma mix {q a b z : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hz : a + b ≤ z) :
    q * (rightBound a - rightBound q) +
      (1-q) * (rightBound b - rightBound (1-q)) ≤ rightBound z := by
  have hz' := (add_pos ha hb).trans_le hz
  have hn := hq.1
  have hc := sub_pos.mpr hq.2
  have aux {w y : ℝ} (hw : 0 < w) (hy : 0 < y) :
      w * (Real.log y - Real.log w - Real.log z) ≤ y/z - w := by
    have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hy hw) hz')
    rw [Real.log_div (div_pos hy hw).ne' hz'.ne',Real.log_div hy.ne' hw.ne'] at h
    refine (mul_le_mul_of_nonneg_left h hw.le).trans_eq ?_
    rw [mul_sub,←mul_div_assoc,mul_div_cancel₀ _ hw.ne',mul_one]
  have hsum := div_le_div_of_nonneg_right hz hz'.le
  rw [div_self hz'.ne', add_div] at hsum
  simp only [rightBound,← sub_div,← mul_div_assoc,← add_div]
  apply (div_le_div_iff_of_pos_right log_two_pos).mpr
  linarith [aux hn ha,aux hc hb]

namespace MinProfile

/-- For a homogeneous valuation, the ordinary support has the same
coefficients at all second-letter weights. -/
theorem linear_support (M : MinProfile s h x) (B : SunBounds s) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let t := Real.exp (x p * Real.log 2)
    s t * (p * a / t + (1-p) * b) ≤ b * s (a/b) := by
  let t := Real.exp (x p * Real.log 2)
  have ht : 0 < t := Real.exp_pos _
  have hm := mul_le_mul_of_nonneg_left (M.support B hp (div_nonneg ha hb.le)) hb.le
  refine le_trans (le_of_eq ?_) hm
  change s t * (p * a / t + (1-p) * b) = b * (p * s t * (a/b) / t + (1-p)*s t)
  field_simp

/-- The logarithmic inequality used at an ordered gate. -/
theorem log_support (M : MinProfile s h x) (B : SunBounds s) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    h p + p * rightBound a + (1-p) * rightBound b ≤ rightBound (b * s (a/b)) := by
  have hab := div_pos ha hb
  have hm := M.minimum p hp _ hab
  rw [log_div ha hb] at hm
  rw [log_mul hb (B.pos hab.le)]
  linarith

/-- A second minimizer would force equality in strict concavity of log
at the two different arguments u/t and 1. -/
theorem unique_ratio (M : MinProfile s h x) (B : SunBounds s) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : 0 < u)
    (hm : rightBound (s u) = h p + p * rightBound u) :
    u = Real.exp (x p * Real.log 2) := by
  let t := Real.exp (x p * Real.log 2)
  have ht : 0 < t := Real.exp_pos _
  have hs := B.pos ht.le
  have hprice : rightBound (s t) = h p + p*x p := M.exact_price p hp
  have hr : rightBound t = x p := log_exp_two _
  have hc := sub_pos.mpr hp.2
  have hu' := div_pos hu ht
  by_contra hne
  have hne' : u/t ≠ 1 := fun he ↦ hne ((div_eq_one_iff_eq ht.ne').mp he)
  have hstrict := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr hu') (mem_Ioi.mpr zero_lt_one)
    hne' hp.1 hc (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hstrict
  have h₀ : p * rightBound (u/t) < rightBound (p * (u/t) + (1-p)) := by
    rw [rightBound, rightBound, ← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right log_two_pos).mpr hstrict
  have hv := add_pos (mul_pos hp.1 hu') hc
  have hline : s t * (p * (u/t) + (1-p)) ≤ s u := by
    refine le_trans (le_of_eq ?_) (M.support B hp hu.le)
    dsimp only [t]
    ring
  have h₁ := log_mono (mul_pos hs hv) hline
  rw [log_mul hs hv, hprice, hm] at h₁
  rw [log_div hu ht, hr] at h₀
  linarith

/-- Derive every hypothesis used to eliminate the profile by integration. -/
theorem inequalities (M : MinProfile s h x) (B : SunBounds s) : ProfileInequalities h x := by
  refine ⟨M.zero,M.one,?_,?_,?_⟩
  · intro p hp
    let t := Real.exp (x p * Real.log 2)
    have ht : 0 < t := Real.exp_pos _
    have hs := B.pos ht.le
    have h1 : rightBound 1 = 0 := by simp [rightBound]
    have hprice : rightBound (s t) = h p + p*x p := M.exact_price p hp
    rw [← hprice,left_as_log]
    constructor
    · rw [← h1]
      exact log_mono zero_lt_one ((le_max_right t 1).trans (B.lower t ht.le))
    · have l : (1-p)*s t ≤ 1 := (M.endpoint_support B hp).1
      have hm := log_mono (mul_pos (sub_pos.mpr hp.2) hs) l
      rw [log_mul (sub_pos.mpr hp.2) hs,h1] at hm
      linarith
  · intro p hp
    let t := Real.exp (x p * Real.log 2)
    have ht : 0 < t := Real.exp_pos _
    have hs := B.pos ht.le
    have hprice : rightBound (s t) = h p + p*x p := M.exact_price p hp
    have hr : rightBound t = x p := log_exp_two _
    have l : p * s t ≤ t := (M.endpoint_support B hp).2
    have hm := log_mono (mul_pos hp.1 hs) l
    rw [log_mul hp.1 hs,hr,hprice] at hm
    have hh := log_mono ht ((le_max_left t 1).trans (B.lower t ht.le))
    rw [hr,hprice] at hh
    constructor <;> linarith
  · intro p hp q hq
    let t := Real.exp (x p * Real.log 2)
    let u := Real.exp (x q * Real.log 2)
    have ht : 0 < t := Real.exp_pos _
    have hu : 0 < u := Real.exp_pos _
    have hs := B.pos ht.le
    have hprice : rightBound (s t) = h p + p*x p := M.exact_price p hp
    have hprice' : rightBound (s u) = h q + q*x q := M.exact_price q hq
    have hr : rightBound t = x p := log_exp_two _
    have hr' : rightBound u = x q := log_exp_two _
    constructor
    · have hc := sub_pos.mpr hp.2
      have l : p*s t*u/t + (1-p)*s t ≤ s u := M.support B hp hu.le
      have ha := mul_pos hp.1 hs
      have hm := mix hq (div_pos (mul_pos ha hu) ht) (mul_pos hc hs) l
      rw [log_div (mul_pos ha hu) ht,log_mul ha hu,log_mul hp.1 hs,log_mul hc hs,
        hr,hr',hprice,hprice'] at hm
      rw [left_as_log,left_as_log]
      linarith
    · have hm := M.minimum q hq _ ht
      rw [hr,hprice] at hm
      linarith

end MinProfile

end Shannon
