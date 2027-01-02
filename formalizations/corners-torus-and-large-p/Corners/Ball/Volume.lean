module

public import Corners.Chart
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Euclidean balls in the coordinates of the quotient map -/

@[expose] public section
noncomputable section
namespace Corners.Ball
open MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace

variable {d n : ℕ} {R : ℝ}

def rad (x : Vec d) := ‖WithLp.toLp 2 x‖

@[fun_prop] lemma rad_continuous : Continuous (@rad d) :=
  (PiLp.continuous_toLp _ _).norm

lemma rad_nn (x : Vec d) : 0 ≤ rad x := norm_nonneg _
@[simp] lemma rad_zero : rad (0 : Vec d) = 0 := by simp [rad]
lemma rad_sq (x : Vec d) : rad x ^ 2 = ∑ i, x i ^ 2 := by
  simp only [rad, EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

lemma le_rad (x : Vec d) (i : Fin d) : |x i| ≤ rad x := by
  simpa [rad, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

lemma rad_add (x y : Vec d) : rad (x+y) ≤ rad x + rad y := by
  unfold rad
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma rad_nsmul (x : Vec d) (p : ℕ) : rad (p • x) = p * rad x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,rad,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),rad]

def coords (n : ℕ) : Vec (n+1) ≃ᵐ ℝ × Vec n :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

lemma coords_vol (n : ℕ) : MeasurePreserving (coords n) :=
  volume_preserving_piFinSuccAbove _ _

lemma coords_add (x y : Vec (n+1)) :
    coords n (x+y) = coords n x + coords n y := rfl

lemma rad_coords (x : Vec (n+1)) :
    rad x ^ 2 = (coords n x).1 ^ 2 + rad (coords n x).2 ^ 2 := by
  rw [rad_sq,Fin.sum_univ_succ,rad_sq]
  rfl

lemma rad_pair (t : ℝ) (x : Vec n) :
    rad ((coords n).symm (t,x)) ^ 2 = t^2 + rad x ^ 2 := by
  rw [rad_coords,MeasurableEquiv.apply_symm_apply]

def disk (d : ℕ) (R : ℝ) := {x : Vec d | rad x ≤ R}
def vol (d : ℕ) (R : ℝ) := volume.real (disk d R)

lemma disk_meas : MeasurableSet (disk d R) :=
  measurableSet_le rad_continuous.measurable measurable_const

lemma disk_eq : disk d R =
    WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
  ext x
  simp [disk,rad]

lemma disk_fin : volume (disk d R) ≠ ⊤ := by
  rw [disk_eq,(PiLp.volume_preserving_toLp _).measure_preimage
    measurableSet_closedBall.nullMeasurableSet]
  exact measure_closedBall_lt_top.ne

lemma vol_eq (hd : 0 < d) (hr : 0 ≤ R) :
    vol d R = R^d * (√π ^ d / Gamma (d/2+1)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [vol,measureReal_def,disk_eq,(PiLp.volume_preserving_toLp _).measure_preimage
    measurableSet_closedBall.nullMeasurableSet,EuclideanSpace.volume_closedBall,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by have := Gamma_pos_of_pos (show 0 < (d:ℝ)/2+1 by positivity); positivity)]

lemma vol_pos (hd : 0 < d) (hr : 0 < R) : 0 < vol d R := by
  rw [vol_eq hd hr.le]
  have := Gamma_pos_of_pos (show 0 < (d:ℝ)/2+1 by positivity)
  positivity

lemma vol_scale (hd : 0 < d) (hr : 0 ≤ R) {a : ℝ} (ha : 0 ≤ a) :
    vol d (a*R) = a^d * vol d R := by
  rw [vol_eq hd hr,vol_eq hd (mul_nonneg ha hr), mul_pow,mul_assoc]

/-- The half-step Gamma inequality follows from log convexity. -/
lemma gamma_half {s : ℝ} (hs : 0 < s) :
    √s * Gamma (s+1/2) ≤ Gamma (s+1) := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs (show 0 < s+1 by positivity)
    one_half_pos one_half_pos (by norm_num)
  rw [show 1/2*s + 1/2*(s+1) = s+1/2 by ring, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  apply (mul_le_mul_of_nonneg_left h (sqrt_nonneg s)).trans
  rw [← mul_assoc, ← sqrt_mul hs.le, ← Gamma_add_one hs.ne',mul_self_sqrt
    (Gamma_pos_of_pos (by positivity)).le]

lemma vol_step (hn : 0 < n) (hr : 0 < R) :
    √(↑(n+1) : ℝ) * vol (n+1) R ≤ 4*R * vol n R := by
  have hs : 0 < (↑(n+1) : ℝ)/2 := by positivity
  have h := gamma_half hs
  rw [show (↑(n+1):ℝ)/2+1/2 = (n:ℝ)/2+1 by push_cast; ring] at h
  have hg := Gamma_pos_of_pos (show 0 < (n:ℝ)/2+1 by positivity)
  have hg' := Gamma_pos_of_pos (show 0 < (↑(n+1):ℝ)/2+1 by positivity)
  have a : √(↑(n+1) : ℝ) * √π ≤ 4 * √((↑(n+1):ℝ)/2) := by
    rw [← sqrt_mul (by positivity)]
    have b : 4 * √((↑(n+1):ℝ)/2) = √(16*((↑(n+1):ℝ)/2)) := by
      rw [sqrt_mul (by norm_num),show √(16:ℝ) = 4 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)]
    rw [b]
    apply sqrt_le_sqrt
    nlinarith [mul_lt_mul_of_pos_left pi_lt_four (show 0 < (↑(n+1):ℝ) by positivity)]
  have b : √(↑(n+1):ℝ) * √π * Gamma (↑n/2+1) ≤ 4 * Gamma (↑(n+1)/2+1) :=
    (mul_le_mul_of_nonneg_right a hg.le).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))
  rw [vol_eq (Nat.succ_pos _) hr.le,vol_eq hn hr.le,pow_succ,pow_succ]
  field_simp
  convert! b using 1 <;> push_cast <;> ring_nf

lemma fiber_lower {X Y : Type} [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {E : Set (X × Y)} {B : Set X} {c : ℝ} (hE : MeasurableSet E)
    (fE : volume E ≠ ⊤) (hB : MeasurableSet B)
    (h : ∀ x ∈ B, c ≤ volume.real (Prod.mk x ⁻¹' E)) :
    volume.real B * c ≤ volume.real E := by
  have H : volume B * ENNReal.ofReal c ≤ volume E := by
    rw [mul_comm, ← setLIntegral_const,← lintegral_indicator hB,
      Measure.volume_eq_prod,Measure.prod_apply hE]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (h x hx)).trans ENNReal.ofReal_toReal_le
    · rw [indicator_of_notMem hx]; exact bot_le
  have k := ENNReal.toReal_mono fE H
  rw [ENNReal.toReal_mul] at k
  rcases le_total 0 c with hc|hc
  · rw [ENNReal.toReal_ofReal hc] at k; exact k
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hc).trans measureReal_nonneg

/-- Rotate the first axis so that the point at distance rad x maps to x. -/
lemma rotation (x : Vec (n+1)) :
    ∃ f : ℝ × Vec n ≃ᵐ Vec (n+1), MeasurePreserving f ∧
      (∀ z y, f (z+y) = f z + f y) ∧ f (rad x,0) = x ∧
      ∀ z, rad (f z)^2 = z.1^2 + rad z.2^2 := by
  let u := WithLp.toLp 2 ((coords n).symm (rad x,0))
  let v := WithLp.toLp 2 x
  have hu : ‖u‖ = ‖v‖ := by
    have h : ‖u‖^2 = ‖v‖^2 := by
      change rad ((coords n).symm (rad x,0))^2 = rad x^2
      rw [rad_pair,rad_zero]; ring
    nlinarith [norm_nonneg u,norm_nonneg v]
  let T := (Submodule.span ℝ ({u-v} : Set _))ᗮ.reflection
  let f : ℝ × Vec n ≃ᵐ Vec (n+1) :=
    { toFun := WithLp.ofLp ∘ T ∘ WithLp.toLp 2 ∘ (coords n).symm
      invFun := coords n ∘ WithLp.ofLp ∘ T.symm ∘ WithLp.toLp 2
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      measurable_toFun := (PiLp.volume_preserving_ofLp _).measurable.comp
        (T.measurePreserving.measurable.comp ((PiLp.volume_preserving_toLp _).measurable.comp
        (coords n).symm.measurable))
      measurable_invFun := (coords n).measurable.comp ((PiLp.volume_preserving_ofLp _).measurable.comp
        (T.symm.measurePreserving.measurable.comp (PiLp.volume_preserving_toLp _).measurable)) }
  refine ⟨f, (PiLp.volume_preserving_ofLp _).comp (T.measurePreserving.comp
    ((PiLp.volume_preserving_toLp _).comp ((coords_vol n).symm _))),?_,?_,?_⟩
  · intro z y
    have e : (coords n).symm (z+y) = (coords n).symm z + (coords n).symm y := by
      apply (coords n).injective
      rw [coords_add]; simp
    let L (z : ℝ × Vec n) := WithLp.ofLp (T (WithLp.toLp 2 ((coords n).symm z)))
    change L (z+y) = L z + L y
    simp only [L,e, WithLp.toLp_add,map_add,WithLp.ofLp_add]
  · exact congrArg WithLp.ofLp (Submodule.reflection_sub hu)
  · rintro ⟨t,z⟩
    change ‖T (WithLp.toLp 2 ((coords n).symm (t,z)))‖ ^ 2 = _
    rw [T.norm_map]
    exact rad_pair _ _

end Corners.Ball
