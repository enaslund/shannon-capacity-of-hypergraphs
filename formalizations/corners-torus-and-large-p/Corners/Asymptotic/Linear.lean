module

public import Corners.Gaussian.Overlap
public import Corners.Asymptotic.Expansion

/-! # Linear trial weights and the two one-axis moments -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Set Real

def D (P v : ℝ) (z : Plane) := amp P v z.1 * signal z.1 z.2

def linear (P v l x y : ℝ) := 1 + l*D P v (x,y)

variable {p : ℕ} {P v l : ℝ}

@[fun_prop] lemma D_meas (P v) : Measurable (D P v) :=
  ((amp_meas P v).comp measurable_fst).mul signal_cont.measurable

lemma D_le (hv : 0 < v) (P) (z) : |D P v z| ≤ amp P v z.1 := by
  rw [D,abs_mul,abs_of_nonneg (amp_range hv P _).1]
  exact mul_le_of_le_one_right (amp_range hv P _).1 (signal_bound _ _)

lemma D_bound (hv : 0 < v) (P z) : |D P v z| ≤ 2 :=
  (D_le hv _ _).trans (amp_range hv P _).2

lemma D_int (hv : 0 < v) (P) : Integrable (D P v) (joint v) :=
  (integrable_const (2:ℝ)).mono' (D_meas _ _).aestronglyMeasurable (ae_of_all _ fun _ => D_bound hv _ _)

lemma D_mean (hp : 0 < P) (hv : 0 < v) :
    (∫ z, D P v z ∂joint v) = overlap P v * decay v := by
  unfold D
  rw [integral_signal hv,mean_amp hp hv]

lemma D_second (hp : 0 < P) (hv : 0 < v) :
    (∫ z, D P v z ^ 2 ∂joint v) = overlap P v * ((1+decay v^4)/2) := by
  unfold D
  rw [integral_signal_sq hv,amp_moment hp hv 2 (Or.inr rfl)]

lemma linear_rule (hp : Odd p) (hv : 0 < v) (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    Trial.Rule p (gaussian v) (linear p v l) := by
  refine Trial.of_pairs (by exact_mod_cast hp.pos) (bell hv)
    (fun x y => near_one hl hu (D_bound hv _ _)) ?_ ?_ ?_
  · intro x y k; simp [linear,D,shift_period]
  · intro x hx y
    have eq := (amp_compl hv hx).2
    simp only [linear,D,odd_flip hp]
    linarith [congrArg (· * (l * signal x y)) eq]
  · intro x h k y; simp [linear,D,amp_zero h k]

lemma linear_meas (P v l) : Measurable (Function.uncurry (linear P v l)) :=
  measurable_const.add (measurable_const.mul (D_meas _ _))

lemma linear_upper (hv : 0 < v) (hl : 0 ≤ l) (P x y) :
    linear P v l x y ≤ 1+2*l := by
  have k := (abs_le.mp (D_bound hv P (x,y))).2
  unfold linear
  nlinarith

end Corners.Gauss
