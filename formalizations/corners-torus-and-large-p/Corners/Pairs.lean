module

public import Corners.Trim

/-! # Consistency on the antidiagonals

Average the common value over each section of positive measure. Empty
and null sections are assigned the standard lift and can be discarded.
-/

public section
noncomputable section
namespace Corners
open Set MeasureTheory

theorem consistent {d q : ℕ} {a b : Torus d → Vec d} {S : Block d}
    (hm : MeasurableSet S) (ha : Lift q a) (hb : Lift q b)
    (e : ∀ x y h, (x+h,y) ∈ S → (x,y+h) ∈ S → a (x+h) + b y = a x + b (y+h)) :
    ∃ (c : Torus d → Vec d) (T : Block d), Lift q c ∧ MeasurableSet T ∧ T ⊆ S ∧
      volume T = volume S ∧ ∀ x y, (x,y) ∈ T → a x + b y = c (x+y) := by
  let U := (fun z : Torus d × Torus d => (z.1 - z.2,z.2)) ⁻¹' S
  let F (t) := Prod.mk t ⁻¹' U
  let V := {t | volume (F t) ≠ 0}
  have hu : MeasurableSet U := hm.preimage (by fun_prop)
  have hf (t) : MeasurableSet (F t) := hu.preimage measurable_prodMk_left
  have hv : MeasurableSet V := (measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := volume) hu) (measurable_const (a := 0))).compl
  let f (z : Torus d × Torus d) := a (z.1-z.2) + b z.2
  have h (t : Torus d) {y u} (hy : y ∈ F t) (hs : u ∈ F t) : f (t,y) = f (t,u) := by
    have k := e (t-u) y (u-y) (by rw [show t-u+(u-y) = t-y by abel]; exact hy)
      (by rw [show y+(u-y) = u by abel]; exact hs)
    rw [show t-u+(u-y) = t-y by abel,show y+(u-y) = u by abel] at k
    exact k
  let c := V.piecewise (fun t => (volume.real (F t))⁻¹ • ∫ y, U.indicator f (t,y)) (canonical q d)
  have hc (t) (ht : t ∈ V) {y} (hy : y ∈ F t) : c t = f (t,y) := by
    have k : (fun u => U.indicator f (t,u)) = (F t).indicator (fun _ => f (t,y)) := by
      funext u
      by_cases hs : (t,u) ∈ U
      · rw [indicator_of_mem hs,indicator_of_mem (show u ∈ F t from hs)]
        exact h t hs hy
      · rw [indicator_of_notMem hs,indicator_of_notMem (show u ∉ F t from hs)]
    rw [show c _ = _ from Set.piecewise_eq_of_mem _ _ _ ht,k,
      integral_indicator_const _ (hf t),measureReal_def,
      inv_smul_smul₀ ((ENNReal.toReal_pos ht (measure_ne_top volume (F t))).ne')]
  have cl : Lift q c := by
    obtain ⟨M,hM⟩ := ha.2.1
    obtain ⟨N,hN⟩ := hb.2.1
    refine ⟨?_,⟨max 1 (M+N),?_⟩,?_⟩
    · have hm : Measurable f := (ha.1.comp (measurable_fst.sub measurable_snd)).add
        (hb.1.comp measurable_snd)
      exact Measurable.piecewise hv
        ((measurable_measure_prodMk_left (ν := volume) hu).ennreal_toReal.inv.smul
          (hm.indicator hu).stronglyMeasurable.integral_prod_right'.measurable)
        (lift_canonical q d).1
    · intro t i
      by_cases ht : t ∈ V
      · obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero (μ := volume) (s := F t) ht
        rw [hc t ht hy]
        exact (abs_add_le _ _).trans ((add_le_add (hM _ i) (hN _ i)).trans (le_max_right _ _))
      · rw [show c _ = _ from Set.piecewise_eq_of_notMem _ _ _ ht]
        exact le_trans (by rw [canonical,abs_of_nonneg (rep_range _).1]; exact (rep_range _).2.le)
          (le_max_left _ _)
    · intro t i
      by_cases ht : t ∈ V
      · obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero (μ := volume) (s := F t) ht
        rw [hc t ht hy]
        simp only [f,Pi.add_apply,AddCircle.coe_add,ha.2.2,hb.2.2,← smul_add,
          Pi.sub_apply,sub_add_cancel]
      · rw [show c _ = _ from Set.piecewise_eq_of_notMem _ _ _ ht]
        exact (lift_canonical q d).2.2 t i
  let W := U ∩ Prod.fst ⁻¹' V
  have mw : MeasurableSet W := hu.inter (hv.preimage measurable_fst)
  have same : volume W = volume U := by
    rw [Measure.volume_eq_prod,Measure.prod_apply mw,Measure.prod_apply hu]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ V
    · have k : Prod.mk t ⁻¹' W = F t := by ext; simp [W,F,ht]
      exact congrArg volume k
    · have k : Prod.mk t ⁻¹' W = ∅ := by ext; simp [W,ht]
      exact (congrArg volume k).trans (measure_empty.trans (not_not.mp ht).symm)
  let g (z : Torus d × Torus d) := (z.1+z.2,z.2)
  have mp : MeasurePreserving g := measurePreserving_add_prod volume volume
  have k : g ⁻¹' U = S := by ext; simp [g,U]
  refine ⟨c,g ⁻¹' W,cl,mw.preimage mp.measurable,?_,?_,?_⟩
  · exact (preimage_mono inter_subset_left).trans k.subset
  · rw [mp.measure_preimage mw.nullMeasurableSet,same,← mp.measure_preimage hu.nullMeasurableSet,k]
  · intro x y hxy
    rw [hc (x+y) hxy.2 (y := y) hxy.1]
    simp [f]

end Corners
