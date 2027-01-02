module

public import Corners.Ball.Order
public import Mathlib.MeasureTheory.Integral.Prod

/-! # A ball intersection cut into two caps -/

@[expose] public section
noncomputable section
namespace Corners.Ball
open Set MeasureTheory Riesz

variable {n : ℕ} {r : ℝ}

def cap (n : ℕ) (r : ℝ) := {x : Vec (n+1) | rad x ≤ r ∧ r/2 ≤ (coords n x).1}

lemma cap_region : Region (cap n r) := ball.inter
  (measurableSet_le measurable_const (coords n).measurable.fst)

lemma cap_slice (hr : 0 ≤ r) (t : ℝ) (z : Vec n) :
    (coords n).symm (t,z) ∈ cap n r ↔ t^2 + rad z^2 ≤ r^2 ∧ r/2 ≤ t := by
  simp only [cap,mem_ofPred_eq,MeasurableEquiv.apply_symm_apply]
  exact and_congr (by
    have k := rad_pair t z
    constructor <;> intro h <;> nlinarith [rad_nn ((coords n).symm (t,z))]) Iff.rfl

lemma cap_scale (n : ℕ) (hr : 0 ≤ r) :
    volume.real (cap n r) = r^(n+1) * volume.real (cap n 1) := by
  rcases hr.eq_or_lt with he|hp
  · subst r
    have h := measureReal_mono (μ := volume)
      (show cap n 0 ⊆ disk _ 0 from fun _ h => h.1) disk_fin
    change volume.real (cap n 0) ≤ vol (n+1) 0 at h
    rw [vol_eq (by omega) le_rfl,zero_pow (by omega),zero_mul] at h
    simp [le_antisymm h measureReal_nonneg]
  have e : cap n r = (fun x : Vec (n+1) => r⁻¹ • x) ⁻¹' cap n 1 := by
    ext x
    have a : (coords n (r⁻¹ • x)).1 = r⁻¹ * (coords n x).1 := rfl
    simp only [cap,mem_ofPred_eq,mem_preimage,rad_scale (inv_pos.mpr hp).le,a,
      inv_mul_le_iff₀ hp,le_inv_mul_iff₀ hp,mul_one,← div_eq_mul_one_div]
  rw [e,measureReal_def,Measure.addHaar_preimage_smul volume (inv_ne_zero hp.ne'),
    Module.finrank_pi,Fintype.card_fin,inv_pow,inv_inv,abs_of_pos (by positivity),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma lens (x : Vec (n+1)) :
    volume.real {y | rad y ≤ rad x ∧ rad (x+y) ≤ rad x} = 2 * volume.real (cap n (rad x)) := by
  obtain ⟨f,hf,hadd,hx,hs⟩ := rotation x
  let r := rad x
  have hr := rad_nn x
  let E := {y | rad y ≤ rad x ∧ rad (x+y) ≤ rad x}
  have hm : MeasurableSet E := disk_meas.inter (disk_meas.preimage (measurable_const.add measurable_id))
  let g (p : ℝ × Vec n) := (coords n).symm (-p.1,p.2)
  let h (p : ℝ × Vec n) := (coords n).symm (r+p.1,p.2)
  have hg : MeasurePreserving g := ((coords_vol n).symm _).comp
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))
  have hh : MeasurePreserving h := ((coords_vol n).symm _).comp
    ((measurePreserving_add_left volume r).prod (MeasurePreserving.id volume))
  let A := g ⁻¹' cap n r
  let B := h ⁻¹' cap n r
  have e : f ⁻¹' E = A ∪ B := by
    ext ⟨t,z⟩
    change (rad (f (t,z)) ≤ r ∧ rad (x+f (t,z)) ≤ r) ↔
      (coords n).symm (-t,z) ∈ cap n r ∨ (coords n).symm (r+t,z) ∈ cap n r
    rw [cap_slice hr,cap_slice hr]
    have a : rad (f (t,z)) ≤ r ↔ t^2 + rad z^2 ≤ r^2 := by
      have k := hs (t,z)
      constructor <;> intro h <;> nlinarith [rad_nn (f (t,z))]
    have b : rad (x+f (t,z)) ≤ r ↔ (r+t)^2 + rad z^2 ≤ r^2 := by
      have k : rad (x+f (t,z))^2 = (r+t)^2 + rad z^2 := by
        have u := hs ((rad x,0)+(t,z))
        rw [hadd,hx,Prod.mk_add_mk,zero_add] at u
        exact u
      constructor <;> intro h <;> nlinarith [rad_nn (x+f (t,z))]
    rw [a,b,neg_sq]
    constructor
    · rintro ⟨a,b⟩
      rcases le_total (r/2) (-t) with k|k
      · exact Or.inl ⟨a,k⟩
      · exact Or.inr ⟨b,by linarith⟩
    · rintro (⟨a,b⟩|⟨a,b⟩) <;> constructor <;> nlinarith
  have hd : AEDisjoint volume A B := by
    apply measure_mono_null (t := {-(r/2)} ×ˢ (univ : Set (Vec n)))
    · rintro ⟨t,z⟩ ⟨a,b⟩
      have i := ((cap_slice hr (-t) z).mp a).2
      have j := ((cap_slice hr (r+t) z).mp b).2
      exact ⟨show t = -(r/2) by linarith,mem_univ _⟩
    · rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  have l : Region A := cap_region.pre hg
  have k : Region B := cap_region.pre hh
  change volume.real E = _
  rw [← hf.measureReal_preimage hm.nullMeasurableSet,e,
      measureReal_union₀ k.meas.nullMeasurableSet hd l.fin k.fin,
      show volume.real A = volume.real (cap n r) from hg.measureReal_preimage cap_region.meas.nullMeasurableSet,
      show volume.real B = volume.real (cap n r) from hh.measureReal_preimage cap_region.meas.nullMeasurableSet,two_mul]

lemma slices {X Y : Type} [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure X)]
    [SFinite (volume : Measure Y)] {A : Set (X × Y)} (ha : Region A) :
    volume.real A = ∫ x, volume.real (Prod.mk x ⁻¹' A) := by
  have hi : Integrable (A.indicator (1 : X × Y → ℝ)) :=
    (integrableOn_const ha.fin).integrable_indicator ha.meas
  rw [← integral_indicator_one ha.meas,Measure.volume_eq_prod,integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← integral_indicator_one (ha.meas.preimage (measurable_prodMk_left (x := x)))]
  rfl

lemma cap_ratio (n : ℕ) : ballRatio (n+1) = 3 * volume.real (cap n 1) / vol (n+1) 1 := by
  have hd := Nat.succ_pos n
  have hv := vol_pos hd (show (0:ℝ) < 1 by norm_num)
  have f : volume.real (largest (n+1)) =
      (2*volume.real (cap n 1)/vol (n+1) 1) * volume.real (order (n+1)) := by
    rw [slices largest_region,slices order_region,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : rad x ≤ 1
    · have l : Prod.mk x ⁻¹' largest _ = {y | rad y ≤ rad x ∧ rad (x+y) ≤ rad x} := by
        ext y; simp [largest,order,h]
      have a : Prod.mk x ⁻¹' order _ = disk _ (rad x) := by ext y; simp [order,disk,h]
      have k := vol_scale hd (show (0:ℝ) ≤ 1 by norm_num) (rad_nn x)
      rw [mul_one] at k
      dsimp only
      rw [l,a,lens,cap_scale n (rad_nn x),← show vol (n+1) (rad x) =
        volume.real (disk _ (rad x)) from rfl,k]
      field_simp
    · simp [show Prod.mk x ⁻¹' largest _ = ∅ by ext y; simp [largest,order,h],
        show Prod.mk x ⁻¹' order _ = ∅ by ext y; simp [order,h]]
  have k := order_volume hd
  rw [ratio_eq,largest_volume hd,f]
  field_simp
  nlinarith [congrArg (fun z => z * volume.real (cap n 1)) k]

end Corners.Ball
