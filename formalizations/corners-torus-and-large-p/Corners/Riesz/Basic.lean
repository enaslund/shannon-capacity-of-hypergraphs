module

public import Corners.Ball.Volume
public import Mathlib.MeasureTheory.Group.Prod

/-! # Measurable triples and changes of variables -/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory
open scoped ENNReal

variable {X Y : Type} [MeasureSpace X] [MeasureSpace Y] {A B C : Set X}

/-- A measurable set of finite volume. -/
structure Region (A : Set X) : Prop where
  meas : MeasurableSet A
  fin : volume A ≠ ⊤

theorem Region.sub (hA : Region A) (hB : MeasurableSet B) (sub : B ⊆ A) : Region B :=
  ⟨hB, ne_of_lt ((measure_mono sub).trans_lt hA.fin.lt_top)⟩

theorem Region.inter (hA : Region A) (hB : MeasurableSet B) : Region (A ∩ B) :=
  hA.sub (hA.meas.inter hB) inter_subset_left

theorem Region.diff (hA : Region A) (hB : MeasurableSet B) : Region (A \ B) :=
  hA.sub (hA.meas.diff hB) sdiff_subset

theorem Region.union (hA : Region A) (hB : Region B) : Region (A ∪ B) :=
  ⟨hA.meas.union hB.meas, ne_of_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hA.fin.lt_top,hB.fin.lt_top⟩))⟩

theorem Region.pre (hA : Region A) {f : Y → X} (hf : MeasurePreserving f) : Region (f ⁻¹' A) :=
  ⟨hA.meas.preimage hf.measurable, by rw [hf.measure_preimage hA.meas.nullMeasurableSet]; exact hA.fin⟩

theorem Region.prod [SFinite (volume : Measure Y)] {D : Set Y} (hA : Region A) (hD : Region D) :
    Region (A ×ˢ D) := by
  refine ⟨hA.meas.prod hD.meas,?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact (ENNReal.mul_lt_top hA.fin.lt_top hD.fin.lt_top).ne

theorem mass_prod [SFinite (volume : Measure Y)] (A : Set X) (D : Set Y) :
    volume.real (A ×ˢ D) = volume.real A * volume.real D := measureReal_prod_prod _ _

variable [SFinite (volume : Measure X)] [AddCommGroup X] [MeasurableAdd₂ X]
  [Measure.IsAddLeftInvariant (volume : Measure X)]

def left (A C : Set X) := (fun p : X × X => (p.1,p.1+p.2)) ⁻¹' (A ×ˢ C)
def right (C B : Set X) := (fun p : X × X => (p.1+p.2,p.2)) ⁻¹' (C ×ˢ B)

lemma Region.left (hA : Region A) (hC : Region C) : Region (Riesz.left A C) :=
  (hA.prod hC).pre (measurePreserving_prod_add volume volume)

lemma Region.right (hC : Region C) (hB : Region B) : Region (Riesz.right C B) :=
  (hC.prod hB).pre (measurePreserving_add_prod volume volume)

lemma mass_left (hA : Region A) (hC : Region C) :
    volume.real (left A C) = volume.real A * volume.real C :=
  ((measurePreserving_prod_add volume volume).measureReal_preimage
    (hA.prod hC).meas.nullMeasurableSet).trans (mass_prod _ _)

lemma mass_right (hC : Region C) (hB : Region B) :
    volume.real (right C B) = volume.real C * volume.real B :=
  ((measurePreserving_add_prod volume volume).measureReal_preimage
    (hC.prod hB).meas.nullMeasurableSet).trans (mass_prod _ _)

omit [Measure.IsAddLeftInvariant (volume : Measure X)] in
lemma Region.tri (hA : Region A) (hB : Region B) (hC : MeasurableSet C) :
    Region (sumsIn A B C) :=
  (hA.prod hB).sub (sumsIn_measurable hA.meas hB.meas hC) (fun _ h => ⟨h.1,h.2.1⟩)

end Corners.Riesz
