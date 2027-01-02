module

public import Corners.Ball.Lens
public import Corners.Gaussian.Plane
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The intersection of two translates of the hexagon -/

@[expose] public section
noncomputable section
namespace Corners.Hex
open Set MeasureTheory Riesz Gauss

def K := {z : Plane | |z.1| ≤ 1 ∧ |z.2| ≤ 1 ∧ |z.1 + z.2| ≤ 1}

lemma region : Region K := by
  have hm : MeasurableSet K := by unfold K; measurability
  refine ⟨hm, ne_of_lt ((measure_mono ?_).trans_lt
    ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).measure_lt_top))⟩
  exact fun z h => ⟨abs_le.mp h.1,abs_le.mp h.2.1⟩

def cut := {z : Plane | -1 ≤ z.1 ∧ -1 ≤ z.2 ∧ z.1 + z.2 < -1}

lemma cut_region : Region cut := by
  refine ⟨by unfold cut; measurability, ne_of_lt ((measure_mono ?_).trans_lt
    ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1:ℝ) 0 ×ˢ Icc (-1:ℝ) 0)).measure_lt_top))⟩
  simp only [subset_def,cut,mem_ofPred_eq,mem_prod,mem_Icc]
  grind

lemma area_cut : volume.real cut = 1/2 := by
  have e : (fun a : ℝ => volume.real (Prod.mk a ⁻¹' cut)) =
      (Icc (-1) 0).indicator (fun a => -a) := by
    ext a
    by_cases h : -1 ≤ a
    · have he : Prod.mk a ⁻¹' cut = Ico (-1) (-1-a) := by
        ext; simp [cut,mem_Ico,h]; grind
      rw [he,Real.volume_real_Ico]
      simp only [indicator,mem_Icc]
      split <;> grind
    · have he : Prod.mk a ⁻¹' cut = ∅ := by ext; simp [cut,h]
      simp [he,show a ∉ Icc (-1:ℝ) 0 by simp [mem_Icc]; grind]
  rw [Ball.slices cut_region,e,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),
    intervalIntegral.integral_neg,integral_id]
  norm_num

def overlap (x : Plane) := {z : Plane | z ∈ K ∧ x + z ∈ K}

lemma area_overlap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    volume.real (overlap (a,b)) = (2-a)*(2-b)-1 := by
  let R := Icc (-1:ℝ) (1-a) ×ˢ Icc (-1:ℝ) (1-b)
  let f := fun z : Plane => -(a,b) - z
  have hf : MeasurePreserving f := Measure.measurePreserving_sub_left volume _
  have hc := cut_region.pre hf
  have hr : volume R ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have sub : cut ∪ f ⁻¹' cut ⊆ R := by
    simp only [subset_def,cut,f,R,mem_union,mem_preimage,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_neg,Prod.snd_neg,mem_prod,mem_Icc]
    grind
  have hd : Disjoint cut (f ⁻¹' cut) := by
    simp only [disjoint_left,cut,f,mem_preimage,mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_neg,Prod.snd_neg]
    grind
  have e : overlap (a,b) = R \ (cut ∪ f ⁻¹' cut) := by
    ext
    simp only [overlap,K,cut,f,R,mem_sdiff,mem_union,mem_preimage,mem_ofPred_eq,Prod.fst_sub,
      Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,mem_prod,mem_Icc,abs_le]
    grind
  rw [e,measureReal_sdiff sub (cut_region.union hc).meas hr,
    measureReal_union hd hc.meas cut_region.fin hc.fin,
    hf.measureReal_preimage cut_region.meas.nullMeasurableSet,area_cut]
  unfold R
  rw [mass_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ 1-a- -1),max_eq_left (by linarith : 0 ≤ 1-b- -1)]
  ring

lemma area : volume.real K = 3 := by
  have e := area_overlap (a := 0) (b := 0) le_rfl le_rfl (by norm_num)
  rw [show overlap (0,0) = K by change overlap 0 = _; ext; simp [overlap]] at e
  norm_num at e
  exact e

end Corners.Hex
