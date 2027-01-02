module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Corners.Torus

@[expose] public section

/-!
Adapted from TorusNote.Kronecker in the companion 3-AP project (Apache-2.0).

# Simultaneous approximation on a torus

Every integer relation on γ must hold on the closure of its multiples.
For the converse, use the distance to the orbit. The function is invariant
under translation by γ, so its Fourier coefficients vanish off the
annihilator of γ. Fourier uniqueness then gives the same invariance
under every point satisfying the relations.
-/

noncomputable section
namespace Corners.Transfer
open UnitAddTorus MeasureTheory Metric
variable {ι : Type} [Fintype ι]

def Respects (γ t : UnitAddTorus ι) :=
  ∀ n : ι → ℤ, (∑ i, n i • γ i) = 0 → (∑ i, n i • t i) = 0

private lemma character_formula (n : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier n x = (AddCircle.toCircle (∑ i, n i • x i) : ℂ) := by
  classical
  suffices ∀ s : Finset ι, ∏ i ∈ s, fourier (n i) (x i) =
      (AddCircle.toCircle (∑ i ∈ s, n i • x i) : ℂ) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,fourier_apply,
      AddCircle.toCircle_add,Circle.coe_mul]

lemma character_one (n : ι → ℤ) (x : UnitAddTorus ι) :
    mFourier n x = 1 ↔ (∑ i, n i • x i) = 0 := by
  rw [character_formula]
  have h := (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0)).eq_iff
    (a := ∑ i, n i • x i) (b := 0)
  simpa using (Circle.coe_inj.trans h)

-- Match the normalization used in the definition of mFourierCoeff.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma coeff_shift (F : UnitAddTorus ι → ℂ) (a : UnitAddTorus ι) (n : ι → ℤ) :
    mFourierCoeff (fun x => F (x-a)) n = mFourier (-n) a * mFourierCoeff F n := by
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  have : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus ι)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
      (G := fun _ : ι => UnitAddCircle)
  rw [← integral_add_left_eq_self (fun x => mFourier (-n) x * F (x-a)) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_left,character_formula,character_formula,character_formula]
  simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib,AddCircle.toCircle_add,
    Circle.coe_mul]
  ring

private lemma shift_invariant {γ t : UnitAddTorus ι} (h : Respects γ t)
    (F : C(UnitAddTorus ι, ℂ)) (hf : ∀ x, F (x-γ) = F x) (x : UnitAddTorus ι) :
    F (x-t) = F x := by
  let G : C(UnitAddTorus ι, ℂ) := ⟨fun y => F (y-t) - F y,by fun_prop⟩
  have hz : mFourierCoeff G = 0 := by
    funext n
    have aux (H : UnitAddTorus ι → ℂ) (hc : Continuous H) : Integrable H volume :=
      integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    have he : mFourierCoeff G n =
        mFourierCoeff (fun y => F (y-t)) n - mFourierCoeff F n := by
      unfold mFourierCoeff
      simp only [G,ContinuousMap.coe_mk,smul_sub]
      exact integral_sub (aux (fun y => mFourier (-n) y • F (y-t)) (by fun_prop))
        (aux (fun y => mFourier (-n) y • F y) (by fun_prop))
    rw [he,coeff_shift,Pi.zero_apply,sub_eq_zero]
    by_cases hn : mFourierCoeff F n = 0
    · rw [hn,mul_zero]
    have hγ := coeff_shift F γ n
    rw [show (fun y => F (y-γ)) = F from funext hf] at hγ
    have hc : mFourier (-n) γ = 1 := mul_right_cancel₀ hn
      (hγ.symm.trans (one_mul _).symm)
    rw [(character_one _ _).mpr (h _ ((character_one _ _).mp hc)),one_mul]
  have hs := hasSum_mFourier_series_apply_of_summable (f := G)
    (by rw [hz]; exact summable_zero) x
  simp only [hz,Pi.zero_apply,zero_smul] at hs
  exact sub_eq_zero.mp (hs.unique hasSum_zero)

theorem kronecker {γ t : UnitAddTorus ι} (h : Respects γ t) {r : ℝ} (hr : 0 < r) :
    ∃ j : ℤ, ‖j • γ - t‖ < r := by
  let S := Set.range (fun j : ℤ => j • γ)
  have hz : (0 : UnitAddTorus ι) ∈ S := ⟨0,zero_smul _ _⟩
  have he : (fun x => x + -γ) '' S = S := by
    ext y
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j-1,by dsimp; rw [sub_smul,one_smul,sub_eq_add_neg]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j+1,rfl⟩,by simp [add_smul]⟩
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun y => (infDist y S : ℂ),Complex.continuous_ofReal.comp (continuous_infDist_pt S)⟩
  have hf (x) : F (x-γ) = F x := by
    have ha := infDist_image (x := x) (t := S) (isometry_add_right (-γ))
    rw [he] at ha
    rw [← sub_eq_add_neg] at ha
    exact congrArg Complex.ofReal ha
  have ht := shift_invariant h F hf t
  simp only [F,ContinuousMap.coe_mk,sub_self,infDist_zero_of_mem hz,Complex.ofReal_inj] at ht
  have hcl := (mem_closure_iff_infDist_zero (Set.nonempty_of_mem hz)).mpr ht.symm
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := Metric.mem_closure_iff.mp hcl r hr
  exact ⟨j,by rwa [← dist_eq_norm,dist_comm]⟩

end Corners.Transfer
