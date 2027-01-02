module

public import Shannon.Plane
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# The three-dimensional construction

Two traversals of a family of truncated planes. Both branches have the
same average area, by invariance of Haar measure under doubling.
-/

noncomputable section
namespace Shannon.Cube
open Set Shape MeasureTheory intervalIntegral

def p : Shape := ⟨6/7, 17/16, 1/10, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
def y (x : ℝ) := 2/3 + 4/3*x
def D (x : ℝ) := p.region (y x)
def F (x : ℝ) := volume.real (D x)
def low := layer (-1/3) (2/3) D
def high := layer (2/3) (7/6) (fun r => ((-2:ℤ) • ·) ⁻¹' D (2-2*r))
def body := low ∪ high

lemma low_open : IsOpen low :=
  layer_open (isOpen_Ioo.preimage continuous_fst |>.inter
    (p.open_region.preimage (f := fun x : ℝ × Pair => (y x.1,x.2)) (by unfold y; fun_prop)))

lemma high_open : IsOpen high :=
  layer_open (isOpen_Ioo.preimage continuous_fst |>.inter
    (p.open_region.preimage (f := fun x : ℝ × Pair => (y (2-2*x.1),(-2:ℤ) • x.2))
      (by unfold y; fun_prop)))

lemma branches :
    volume.real body = 3/4*(∫ x in (-1/3 : ℝ)..2/3, F x) := by
  have hd : Disjoint low high := by
    rw [Set.disjoint_left]
    rintro x ⟨r,⟨a,b⟩,e,_⟩ ⟨s,⟨c,d⟩,e',_⟩
    exact (b.trans c).ne (angle_inj (by linarith) (by linarith) (e.trans e'.symm))
  have hp := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
    (show (-2:ℤ) ≠ 0 by decide)
  have he (x) : volume.real (((-2:ℤ) • ·) ⁻¹' D x) = F x :=
    (hp.prod hp).measureReal_preimage (p.measurable_region (y x)).nullMeasurableSet
  rw [body, measureReal_union hd high_open.measurableSet,low,high,
    layer_volume low_open.measurableSet (by norm_num),
    layer_volume high_open.measurableSet (by norm_num)]
  simp_rw [he]
  change (∫ r in Ioo (-1/3 : ℝ) (2/3), F r)/2 + _ = _
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_of_le (by norm_num),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_of_le (by norm_num),
    integral_comp_sub_mul F (by norm_num), smul_eq_mul,
    show (2:ℝ)-2*(7/6) = -1/3 by ring,show (2:ℝ)-2*(2/3) = 2/3 by ring]
  ring

def w (r x : ℝ) := p.width (y x - r)
def g (x : ℝ) := p.ht (y x)

lemma low_eq : EqOn F (fun x => (R (w 0 x) - R (w 1 x))/(4*p.b)) (uIcc (-1/3) (-3/20)) := by
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  simpa only [F,D,w, sub_zero] using p.area_low (y := y x)
    (by norm_num [y,A,p]; linarith [hx.2])

lemma high_eq : EqOn F (fun x => volume.real (p.region p.top) - p.G (g x)/(16*p.b))
    (uIcc (-3/20) (2/3)) := by
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  unfold F D g
  rw [p.area_high (by norm_num [y,A,p]; linarith [hx.1]),p.area_full]
  ring

lemma int_R (r a b : ℝ) :
    (∫ x in a..b, R (w r x)) = (R₃ (w r b) - R₃ (w r a))/(17/12) := by
  apply primitive (by norm_num) (by unfold R; fun_prop) R₃_deriv
  intro x
  convert (p.width_deriv _).comp x
    ((((hasDerivAt_id' x).const_mul (4/3)).const_add (2/3)).sub_const r) using 1
  · rfl
  norm_num [p]

lemma int_G (a b : ℝ) :
    (∫ x in a..b, p.G (g x)) = (p.G₃ (g b) - p.G₃ (g a))/(-17/6) := by
  apply primitive (by norm_num) (by unfold G; fun_prop) p.G₃_deriv
  intro x
  convert (p.ht_deriv _).comp x
    (((hasDerivAt_id' x).const_mul (4/3)).const_add (2/3)) using 1
  · rfl
  norm_num [p]

lemma low_integral : (∫ x in (-1/3 : ℝ)..(-3/20), F x) = 38722049/1685448000 := by
  have h (r : ℝ) : Continuous (fun x => R (w r x)) := by unfold R w width y; fun_prop
  rw [integral_congr low_eq, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((h 0).intervalIntegrable ..) ((h 1).intervalIntegrable ..),int_R,int_R]
  norm_num [R₃,w,width,p,y,max_def]

lemma high_integral : (∫ x in (-3/20 : ℝ)..2/3, F x) = 672201637/3172064000 := by
  have h : Continuous (fun x => p.G (g x)/(16*p.b)) := by unfold G g ht y; fun_prop
  rw [integral_congr high_eq, intervalIntegral.integral_sub (intervalIntegrable_const)
    (h.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div,int_G,p.area_full]
  norm_num [G₃,R,G,g,ht,p,y,max_def]

theorem measure : volume.real body = 543161644601/3083246208000 := by
  have ha := ContinuousOn.congr (by unfold R w width y; fun_prop) low_eq
  have hb := ContinuousOn.congr (by unfold G g ht y; fun_prop) high_eq
  rw [branches, ← integral_add_adjacent_intervals ha.intervalIntegrable hb.intervalIntegrable,
    low_integral,high_integral]
  norm_num

end Shannon.Cube
