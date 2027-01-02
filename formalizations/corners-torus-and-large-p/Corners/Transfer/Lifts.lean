module

public import Corners.Transfer.Transport
public import Corners.Chart
import Mathlib.MeasureTheory.Function.Floor

/-! # Discretizing bounded lifts and correcting the phases -/

@[expose] public section
noncomputable section
namespace Corners.Transfer
open MeasureTheory Filter

lemma mesh {E : Type} [SeminormedAddCommGroup E] (f : ℤ → E)
    {K : Set E} (hk : IsCompact K) (hf : ∀ j, f j ∈ K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (s : Finset E) (c : ℤ → ↥s), ∀ i j, c i = c j → ‖f i - f j‖ < ρ := by
  classical
  obtain ⟨s,_,hs,h⟩ := hk.finite_cover_balls (half_pos hρ)
  have ht (j) : ∃ x : ↥hs.toFinset, dist (f j) x.val < ρ/2 := by
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp (h (hf j))
    exact ⟨⟨x,hs.mem_toFinset.mpr hx⟩,he⟩
  choose c hc using ht
  refine ⟨hs.toFinset,c,fun i j e => ?_⟩
  have hi := hc i
  rw [e] at hi
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (f i) (f j) (c j).val, hc j]

variable {d q : ℕ} {θ : Torus d} {f : ℤ → Vec d} {J : Torus d → ℤ}

lemma lift_mesh (hf : IntLift θ f) :
    ∃ (s : Finset (Vec d)) (a : ℤ → ↥s), ∀ i j, a i = a j → ‖f i - f j‖ < 1/10 := by
  obtain ⟨M,hM⟩ := hf.1
  apply mesh f (isCompact_closedBall 0 (max 0 M)) _ (by norm_num)
  intro j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr fun i =>
    (hM _ i).trans (le_max_right _ _)

def center (t : UnitAddCircle) : ℝ := rep t - ↑(round (rep t))

@[fun_prop] lemma center_meas : Measurable center := by
  unfold center
  simp_rw [round_eq]
  exact measurable_rep.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (measurable_rep.add_const _).floor)

lemma center_spec (t : UnitAddCircle) : (center t : UnitAddCircle) = t ∧ |center t| = ‖t‖ := by
  have hz : (((round (rep t) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round (rep t), by rw [zsmul_eq_mul,mul_one]⟩
  refine ⟨by rw [center,AddCircle.coe_sub,coe_rep,hz,sub_zero],?_⟩
  simpa [center] using (UnitAddCircle.norm_eq (x := rep t)).symm

def error (θ : Torus d) (q : ℕ) (J : Torus d → ℤ) (x : Torus d) : Vec d :=
  fun i => center ((q • x - J x • θ) i)

lemma error_bound (he : ∀ x, ‖J x • θ - q • x‖ < 1/10) (x) (i) :
    |error θ q J x i| < 1/10 := by
  rw [error,(center_spec _).2]
  exact (norm_le_pi_norm _ i).trans_lt ((norm_sub_rev _ _).trans_lt (he x))

def shifted (θ : Torus d) (q : ℕ) (J : Torus d → ℤ) (f : ℤ → Vec d) (u : ℤ)
    (z : Vec d) (x : Torus d) : Vec d := f (u+J x) - z + error θ q J x

lemma shifted_lift (hf : IntLift θ f) (hm : Measurable J) (he : ∀ x, ‖J x • θ - q • x‖ < 1/10)
    {u : ℤ} {z : Vec d} (hz : ∀ i, (z i : UnitAddCircle) = u • θ i) :
    Lift q (shifted θ q J f u z) := by
  obtain ⟨M,hM⟩ := hf.1
  refine ⟨?_,⟨M + ‖z‖ + 1/10,fun x i => ?_⟩,fun x i => ?_⟩
  · have a := (measurable_of_countable f).comp ((measurable_const (a := u)).add hm)
    have b : Measurable (fun x => J x • θ) :=
      (measurable_of_countable (fun j : ℤ => j • θ)).comp hm
    apply Measurable.add (a.sub measurable_const)
    exact Measurable.of_eval fun i => center_meas.comp ((measurable_pi_apply i).comp
      ((show Measurable (fun x : Torus d => q • x) by fun_prop).sub b))
  · exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (hM _ i) (norm_le_pi_norm z i))) (error_bound he x i).le)
  simp only [shifted,error,Pi.add_apply,Pi.sub_apply,AddCircle.coe_add,AddCircle.coe_sub,
    (center_spec _).1,hf.2,hz,add_smul,Pi.smul_apply]
  abel

end Corners.Transfer
