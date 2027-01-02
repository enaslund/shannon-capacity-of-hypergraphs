module

public import F7AP.Growth
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The quadratic formula and the complex spectral radius

The determinant factors with real roots r and trace minus r. The latter
has absolute value at most r. This identifies the formula in the exact
bound with Mathlib's spectral radius.
-/

public section
namespace Shannon.Seven

lemma spectral {M : Mat} (p : Positive M) :
    spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal (radius2 M) := by
  let r := radius2 M
  let s := M 0 0 + M 1 1 - r
  obtain ⟨⟨u, v, _⟩, e⟩ := characteristic p
  have a := p 0 0
  have d := p 1 1
  have hr : 0 < r := a.trans u
  have hs : |s| ≤ r := abs_le.mpr (by unfold s r; constructor <;> linarith)
  have mem (z : ℂ) : z ∈ spectrum ℂ (M.map Complex.ofReal) ↔ z = r ∨ z = s := by
    have expand : (z - M 0 0) * (z - M 1 1) - (M 0 1 : ℂ) * M 1 0 = (z - r) * (z - s) := by
      have h := congrArg Complex.ofReal e
      simp only [Complex.ofReal_mul, Complex.ofReal_sub] at h
      unfold s r
      push_cast
      linear_combination h
    simp [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two,
      Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, expand, sub_eq_zero]
    tauto
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (le_iSup₂_of_le (r : ℂ) ((mem _).mpr (.inl rfl)) ?_)
  · change ‖z‖ₑ ≤ _
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rcases (mem z).mp hz with rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs
  · change _ ≤ ‖(r : ℂ)‖ₑ
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

end Shannon.Seven
