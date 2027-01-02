module

public import Corners.Integer.Variance
public import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # From square radii to symmetric natural density -/

@[expose] public section
noncomputable section
namespace Corners.Orbit
open MeasureTheory Filter Topology Finset
open scoped Classical

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]

lemma on_squares {a : ℝ} {X : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (X n))
    (hb : ∀ n ω, |X n ω - a| ≤ 1)
    (hv : ∀ n, (∫ ω, (X n ω - a)^2) ≤ 4 / (2*n+1:ℝ)) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => X (n^2) ω) atTop (𝓝 a) := by
  let f (n : ℕ) (ω : Ω) := (X (n^2) ω - a)^2
  have hf (n) : Measurable (f n) := by unfold f; fun_prop
  have hi (n) : Integrable (f n) := Integrable.of_bound (hf n).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      simpa [f,Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (n^2) ω) 2)
  have hs : Summable (fun n : ℕ => 8 * (1 / (↑(n+1):ℝ)^2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide))).mul_left 8
  have ht : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω)) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hf n).ennreal_ofReal.aemeasurable)]
    apply ne_of_lt
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := ∑' n : ℕ, 8 * (1 / (↑(n+1):ℝ)^2)))
    rw [ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) hs]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (hv (n^2)).trans ?_
    push_cast
    field_simp
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  filter_upwards [ae_lt_top (Measurable.tsum (fun n => (hf n).ennreal_ofReal)) ht] with ω h
  have hk : Summable (fun n => f n ω) := by
    simpa only [f, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [f,Real.norm_eq_abs,Real.sqrt_sq_eq_abs] using hk.tendsto_atTop_zero.sqrt

def area (n : ℕ) : ℝ := (2*n+1:ℝ)^2

lemma area_pos (n) : 0 < area n := by unfold area; positivity
lemma area_mono : Monotone area := by intro i j h; unfold area; gcongr

lemma area_ratio : Tendsto (fun n : ℕ => area ((n+1)^2) / area (n^2)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1+4/(n:ℝ))^2) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (4:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_add 1).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => (one_le_div (area_pos _)).mpr (area_mono (by gcongr; omega))
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold area
  rw [← div_pow]
  push_cast
  gcongr
  field_simp
  nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

lemma interpolate {u : ℕ → ℝ} {a : ℝ} (hu : Monotone u) (hn : ∀ n, 0 ≤ u n)
    (h : Tendsto (fun n : ℕ => u (n^2) / area (n^2)) atTop (𝓝 a)) :
    Tendsto (fun n => u n / area n) atTop (𝓝 a) := by
  have ht : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n*n)).mono fun _ he => Nat.le_sqrt.mpr he
  have l := (h.div area_ratio one_ne_zero).comp ht
  have r := (((h.comp (tendsto_add_atTop_nat 1)).mul area_ratio)).comp ht
  rw [div_one] at l
  rw [mul_one] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l r
  · intro n
    simp only [Function.comp_apply,Pi.div_apply]
    rw [div_div_div_cancel_right₀ (area_pos _).ne']
    exact div_le_div₀ (hn _) (hu (by rw [sq]; exact Nat.sqrt_le n)) (area_pos _) (area_mono
      (Nat.lt_succ_sqrt' n).le)
  intro n
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ (area_pos _).ne']
  exact div_le_div₀ (hn _) (hu (Nat.lt_succ_sqrt' n).le) (area_pos _) (area_mono
    (by rw [sq]; exact Nat.sqrt_le n))

end Corners.Orbit
