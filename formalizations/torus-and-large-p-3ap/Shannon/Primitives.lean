module

public import Shannon.PlaneArea
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Antiderivatives for the section formulas
-/

namespace Shannon.Shape
noncomputable section
open MeasureTheory Filter Topology Set intervalIntegral

lemma trunc_pow (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ (n+1)) ((↑n+1)*(max 0 x)^n) x := by
  rcases lt_trichotomy x 0 with hl|rfl|hl
  · simp only [max_eq_left hl.le,zero_pow hn,mul_zero]
    apply (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
    exact (gt_mem_nhds hl).mono fun t ht => by simp [max_eq_left (le_of_lt ht)]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Continuous (fun t : ℝ => (max 0 t)^n) := by fun_prop
    simp only [zero_add,max_self,zero_pow hn,mul_zero,zero_pow (Nat.succ_ne_zero n),sub_zero,
      smul_eq_mul]
    have ht : Tendsto (fun t : ℝ => (max 0 t)^n) (𝓝[≠] 0) (𝓝 0) := by
      simpa [hn] using h.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) (x := 0) |>.tendsto
    apply ht.congr
    intro t
    rcases le_or_gt t 0 with h'|h'
    · simp [max_eq_left h',hn]
    · simp only [max_eq_right h'.le,pow_succ']
      field_simp
  · rw [max_eq_right hl.le]
    have h : HasDerivAt (fun t : ℝ => t ^ (n+1)) ((↑n+1)*x^n) x := by
      simpa using! (hasDerivAt_id' x).pow (n+1)
    apply h.congr_of_eventuallyEq
    exact (lt_mem_nhds hl).mono fun t ht => by simp [max_eq_right (le_of_lt ht)]

def R (z : ℝ) := ((max 0 z)^2 - (max 0 (z-1))^2)/2
def R₃ (z : ℝ) := ((max 0 z)^3 - (max 0 (z-1))^3)/6

variable (p : Shape)

def G (h : ℝ) :=
  ((max 0 h)^2*2 - (max 0 (h-p.a))^2 - (max 0 (h-(2-p.a)))^2 -
    (max 0 (h-(4*p.b-2-p.a)))^2/2)/2

def G₃ (h : ℝ) :=
  ((max 0 h)^3*2 - (max 0 (h-p.a))^3 - (max 0 (h-(2-p.a)))^3 -
    (max 0 (h-(4*p.b-2-p.a)))^3/2)/6

lemma R_deriv (x : ℝ) : HasDerivAt R (ramp x) x := by
  have h (z : ℝ) := trunc_pow 1 (by decide) z
  have dh := ((h x).fun_sub ((h _).comp x ((hasDerivAt_id' x).sub_const 1))).div_const 2
  convert dh using 1
  · rfl
  unfold ramp
  ring

lemma R₃_deriv (x : ℝ) : HasDerivAt R₃ (R x) x := by
  have h (z : ℝ) := trunc_pow 2 (by decide) z
  have dh := ((h x).fun_sub ((h _).comp x ((hasDerivAt_id' x).sub_const 1))).div_const 6
  convert dh using 1
  · rfl
  unfold R
  ring

lemma G_deriv (x : ℝ) : HasDerivAt p.G (p.peak x) x := by
  have h (z : ℝ) := trunc_pow 1 (by decide) z
  have d (v : ℝ) := (h _).comp x ((hasDerivAt_id' x).sub_const v)
  have dh := ((((h x).mul_const 2).fun_sub (d p.a)).fun_sub (d (2-p.a))).fun_sub
    ((d (4*p.b-2-p.a)).div_const 2)
  convert dh.div_const 2 using 1
  · rfl
  unfold peak
  ring

lemma G₃_deriv (x : ℝ) : HasDerivAt p.G₃ (p.G x) x := by
  have h (z : ℝ) := trunc_pow 2 (by decide) z
  have d (v : ℝ) := (h _).comp x ((hasDerivAt_id' x).sub_const v)
  have dh := ((((h x).mul_const 2).fun_sub (d p.a)).fun_sub (d (2-p.a))).fun_sub
    ((d (4*p.b-2-p.a)).div_const 2)
  convert dh.div_const 6 using 1
  · rfl
  unfold G
  ring

lemma primitive {f F g : ℝ → ℝ} {m : ℝ} (hm : m ≠ 0)
    (cf : Continuous f) (dF : ∀ x, HasDerivAt F (f x) x)
    (dg : ∀ x, HasDerivAt g m x) (a b : ℝ) :
    (∫ x in a..b, f (g x)) = (F (g b) - F (g a))/m := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have dh (x : ℝ) : HasDerivAt (fun t => F (g t)/m) (f (g x)) x := by
    simpa only [Function.comp_def, mul_div_cancel_right₀ _ hm] using
      ((dF _).comp x (dg x)).div_const m
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => dh x) ((cf.comp cg).intervalIntegrable _ _),
    sub_div]


lemma width_deriv (q : ℝ) : HasDerivAt p.width p.b q := by
  simpa only [mul_one] using! ((hasDerivAt_id' q).const_mul p.b).const_add (2/3)

lemma ht_deriv (q : ℝ) : HasDerivAt p.ht (-2*p.b) q := by
  simpa only [mul_one,neg_mul] using! ((hasDerivAt_id' q).const_mul (2*p.b)).const_sub (2/3+2*p.b)

lemma high_integral (y : ℝ) (h : p.A+1 ≤ y) :
    (∫ q in Ioo (p.A+1) (min y p.top), p.peak (p.ht q)) =
      (p.G (2-2*p.L) - p.G (p.ht y)) / (2*p.b) := by
  have he : p.ht (p.A+1) = 2 - 2*p.L := by unfold ht; linarith only [p.base]
  have hg {x : ℝ} (hx : x ≤ 0) : p.G x = 0 := by
    unfold G
    rw [max_eq_left hx, max_eq_left (by linarith [p.ha]),
      max_eq_left (by linarith [p.ha']),max_eq_left (by linarith [p.hb,p.ha'])]
    norm_num
  have ht : p.G (p.ht (min y p.top)) = p.G (p.ht y) := by
    rcases le_total y p.top with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hg, hg] <;> unfold ht <;>
        linarith only [p.endpt,mul_le_mul_of_nonneg_left h p.bpos.le]
  have hb := p.bpos
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_of_le (le_min h p.first_range.1.le),
    primitive (show -2*p.b ≠ 0 by exact mul_ne_zero (by norm_num) hb.ne')
      (by unfold peak; fun_prop) p.G_deriv p.ht_deriv, he, ht]
  ring

lemma low_integral (l : ℝ) :
    (∫ q in l..l+1, ramp (p.width q)) = (R (p.width (l+1))-R (p.width l)) / p.b :=
  primitive p.bpos.ne' (by unfold ramp; fun_prop) R_deriv p.width_deriv _ _

lemma area_low {y : ℝ} (h : y ≤ p.A+1) :
    volume.real (p.region y) = (R (p.width y)-R (p.width (y-1))) / (4*p.b) := by
  have hs : p.start y = y-1 := min_eq_right (by linarith)
  rw [p.area_layers, low_integral, hs, sub_add_cancel,
    Ioo_eq_empty_of_le ((min_le_left y p.top).trans h), setIntegral_empty]
  ring

lemma area_high {y : ℝ} (h : p.A+1 ≤ y) :
    volume.real (p.region y) = (R (p.L+p.b)-R p.L)/ (4*p.b) +
      (p.G (2-2*p.L) - p.G (p.ht y)) / (16*p.b) := by
  have hs : p.start y = p.A := min_eq_left (by linarith)
  have h₁ : p.width p.A = p.L := by unfold width; linarith only [p.base]
  have h₂ : p.width (p.A+1) = p.L+p.b := by unfold width; linarith only [p.base]
  rw [p.area_layers, low_integral, hs, h₁, h₂,high_integral p y h]
  ring

lemma area_full :
    volume.real (p.region p.top) =
      (R (p.L+p.b)-R p.L)/ (4*p.b) + p.G (2-2*p.L) / (16*p.b) := by
  rw [p.area_high p.first_range.1.le, show p.ht p.top = 0 by unfold ht; linarith only [p.endpt]]
  have H : p.G 0 = 0 := by
    unfold G
    rw [max_self,max_eq_left (by linarith [p.ha]),
      max_eq_left (by linarith [p.ha']),max_eq_left (by linarith [p.hb,p.ha'])]
    norm_num
  rw [H,sub_zero]

end
end Shannon.Shape
