module

public import Corners.Hex.Tiling
public import Corners.Hex.Symmetry

/-! # Exact sum probability for the two-dimensional lattice -/

@[expose] public section
noncomputable section
namespace Corners.Hex
open Set MeasureTheory Gauss

def closed := {x : Vec 2 | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}

lemma coords : MeasurePreserving (fun x : Vec 2 => (x 0, x 1)) := volume_preserving_finTwoArrow ℝ

lemma boundary : H =ᵐ[volume] closed := by
  have e : ∀ᵐ a : ℝ, a ≠ 1 := by simp [ae_iff]
  have h : ∀ᵐ z : Plane, z.1 ≠ 1 ∧ z.2 ≠ 1 ∧ z.1+z.2 ≠ 1 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae e).and
      ((Measure.quasiMeasurePreserving_snd.ae e).and ((quasiMeasurePreserving_add volume volume).ae e))
  filter_upwards [coords.quasiMeasurePreserving.ae h] with x hx
  apply propext
  simp only [H,closed,mem_ofPred_eq,mem_Ico,abs_le]
  grind

lemma value : volume.real closed = 3 ∧ gamma closed = 7/12 ∧ gamma H = 7/12 := by
  have v : volume.real closed = volume.real K :=
    coords.measureReal_preimage region.meas.nullMeasurableSet
  have t : volume.real (sumsIn closed closed closed) = volume.real (sumsIn K K K) :=
    (coords.prod coords).measureReal_preimage (region.tri region region.meas).meas.nullMeasurableSet
  have e : sumsIn H H H =ᵐ[volume] sumsIn closed closed closed := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp boundary,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp boundary,
      (quasiMeasurePreserving_add volume volume).ae_eq_comp boundary] with z h k l
    simp only [Function.comp_apply] at h k l
    exact propext (by simp [sumsIn,h,k,l])
  rw [gamma,gamma,measureReal_congr e,measureReal_congr boundary,v,t,area,triples]
  norm_num

end Corners.Hex
