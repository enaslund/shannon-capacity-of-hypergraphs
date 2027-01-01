module

public import Shannon.Torus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Angular coordinates and sections of product tori

An angle has period two. A family of sets of remaining coordinates
can be integrated over any first-coordinate interval of length at
most two.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory intervalIntegral

def angle : ℝ →+ UnitAddCircle where
  toFun r := ((r/2 : ℝ) : UnitAddCircle)
  map_zero' := by simp
  map_add' x y := by rw [add_div,AddCircle.coe_add]

lemma angle_apply (x : ℝ) : angle x = ((x/2 : ℝ) : UnitAddCircle) := rfl

@[fun_prop]
lemma angle_cont : Continuous angle := by
  change Continuous (fun x : ℝ => ((x/2 : ℝ) : UnitAddCircle))
  fun_prop

lemma angle_open : IsOpenMap angle := by
  have h : IsOpenMap (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.isOpenMap_coe
  convert h.comp (Homeomorph.mulRight₀ ((2 : ℝ)⁻¹) (by norm_num)).isOpenMap using 1
  ext x
  exact congrArg (fun r : ℝ => (r : UnitAddCircle)) (div_eq_mul_inv x 2)

lemma angle_zero {x : ℝ} (h : angle x = 0) : ∃ k : ℤ, x = 2*k := by
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul,mul_one] at hk
  exact ⟨k, by linarith⟩

lemma angle_two : angle 2 = 0 := by
  rw [angle_apply, div_self (by norm_num)]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1,one_zsmul _⟩

lemma angle_inj {x y : ℝ} (h₁ : x < y+2) (h₂ : y < x+2) (h : angle x = angle y) :
    x = y := by
  obtain ⟨k,hk⟩ := angle_zero (x := x-y) (by rw [map_sub,h,sub_self])
  have hl : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
  have hr : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  rw [show k = 0 by omega, Int.cast_zero] at hk
  linarith

lemma angle_no_zero {x : ℝ} (h₁ : 0 < x) (h₂ : x < 2) : angle x ≠ 0 := by
  intro h
  exact h₁.ne' (angle_inj (y := 0) (by linarith) (by linarith) (by rw [map_zero,h]))

lemma angle_wrap {x : ℝ} (h₁ : 0 < x) (h₂ : x < 4) (h : angle x = 0) : x = 2 :=
  angle_inj (by linarith) (by linarith) (h.trans angle_two.symm)

lemma angle_integral (l : ℝ) (f : UnitAddCircle → ℝ) :
    ∫ x, f x = (∫ r in l..l+2, f (angle r)) / 2 := by
  rw [← UnitAddCircle.intervalIntegral_preimage (l/2)]
  simp only [angle_apply, div_eq_mul_inv]
  rw [integral_comp_mul_right (fun r : ℝ => f r) (by norm_num),
    show (l+2)*2⁻¹ = l*2⁻¹+1 by ring, smul_eq_mul, inv_inv]
  ring

lemma integrate_angle {l u : ℝ} (f : UnitAddCircle → ℝ) (F : ℝ → ℝ)
    (hu : u ≤ l+2) (h : ∀ r ∈ Ioo l (l+2), f (angle r) = if r < u then F r else 0) :
    ∫ x, f x = (∫ r in Ioo l u, F r) / 2 := by
  rw [angle_integral l, integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := (Iio u).indicator F)
    (fun x hx => by simp only [indicator, mem_Iio]; exact h x hx),
    setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hu]

def band (l u : ℝ) := angle '' Ioo l u

lemma band_open (l u : ℝ) : IsOpen (band l u) := angle_open _ isOpen_Ioo

lemma band_volume {l u : ℝ} (h : u ≤ l+2) :
    volume.real (band l u) = max 0 (u-l) / 2 := by
  rw [← integral_indicator_one (band_open l u).measurableSet]
  have hh (r) (hr : r ∈ Ioo l (l+2)) : angle r ∈ band l u ↔ r < u := by
    refine ⟨?_, fun e => ⟨r,⟨hr.1,e⟩,rfl⟩⟩
    rintro ⟨x,⟨hx,hx'⟩,he⟩
    obtain rfl := angle_inj (by linarith [hr.1]) (by linarith [hr.2]) he
    exact hx'
  rw [integrate_angle _ (fun _ => 1) h
    (fun x hx => by simp [indicator, hh x hx]),setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal',max_comm]

variable {A : Type}

def layer (l u : ℝ) (S : ℝ → Set A) : Set (UnitAddCircle × A) :=
  {x | ∃ r ∈ Ioo l u, angle r = x.1 ∧ x.2 ∈ S r}

lemma layer_open [TopologicalSpace A] {l u : ℝ} {S : ℝ → Set A}
    (h : IsOpen {x : ℝ × A | x.1 ∈ Ioo l u ∧ x.2 ∈ S x.1}) : IsOpen (layer l u S) := by
  convert (angle_open.prodMap (IsOpenMap.id (X := A))) _ h using 1
  ext ⟨a,b⟩
  constructor
  · rintro ⟨r,hr,ha,hb⟩
    exact ⟨(r,b), ⟨hr,hb⟩, Prod.ext ha rfl⟩
  · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,he⟩
    obtain ⟨rfl,rfl⟩ : angle r = a ∧ y = b := Prod.mk.inj he
    exact ⟨r,hr,rfl,hy⟩

variable [MeasureSpace A] [IsFiniteMeasure (volume : Measure A)]

lemma volume_sections {E : Set (UnitAddCircle × A)} (h : MeasurableSet E) :
    volume.real E = ∫ x, volume.real (Prod.mk x ⁻¹' E) := by
  rw [← integral_indicator_one h]
  have hi : Integrable (E.indicator (1 : UnitAddCircle × A → ℝ))
      (volume.prod volume) := (integrable_const _).indicator h
  rw [show (volume : Measure (UnitAddCircle × A)) = volume.prod volume from rfl,
    integral_prod _ hi]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun x =>
    integral_indicator_one (h.preimage (measurable_const.prodMk measurable_id))

lemma layer_volume {l u : ℝ} {S : ℝ → Set A}
    (h : MeasurableSet (layer l u S)) (hu : u ≤ l+2) :
    volume.real (layer l u S) = (∫ r in Ioo l u, volume.real (S r))/2 := by
  rw [volume_sections h]
  apply integrate_angle _ _ hu
  intro r hr
  by_cases hh : r < u
  · rw [ite_eq_left hh]
    congr 1
    ext x
    refine ⟨?_, fun hx => ⟨r,⟨hr.1,hh⟩,rfl,hx⟩⟩
    rintro ⟨y,⟨hy,hy'⟩,he,hx⟩
    obtain rfl : y = r := angle_inj (by linarith [hr.1]) (by linarith [hr.2]) he
    exact hx
  · suffices Prod.mk (angle r) ⁻¹' layer l u S = ∅ by simp [this,hh]
    apply eq_empty_of_forall_notMem
    rintro x ⟨y,⟨hy,hy'⟩,he,hx⟩
    obtain rfl : y = r := angle_inj (by linarith [hr.1]) (by linarith [hr.2]) he
    exact hh hy'

end
end Shannon
