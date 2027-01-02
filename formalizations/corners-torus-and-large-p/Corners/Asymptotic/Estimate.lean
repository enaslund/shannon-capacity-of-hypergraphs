module

public import Corners.Asymptotic.Mixed

/-! # An explicit lower bound before passing to large moduli -/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open MeasureTheory Real Set

def contribution (P v l : ℝ) (z : Plane) := charge l (D P v z) (D P v (cycle z))

variable {P v l : ℝ} {p : ℕ}

lemma contribution_integral (hp : 0 < P) (hv : 0 < v) (l : ℝ) :
    Integrable (contribution P v l) (joint v) ∧
    (∫ z, contribution P v l z ∂joint v) =
      2/3*l * (overlap P v * decay v) -
      coeff l*l^2 * (overlap P v * ((1+decay v^4)/2)) -
      2*l^2 * (∫ z, mixed P v z ∂joint v) := by
  have h := D_int hv P
  have h₂ : Integrable (fun z => D P v z ^ 2) (joint v) := by
    simp_rw [sq]
    exact h.mul_bdd (D_meas _ _).aestronglyMeasurable (ae_of_all _ fun _ => D_bound hv _ _)
  have a := h.const_mul (2/3*l)
  have b := h₂.const_mul (coeff l*l^2)
  have c := (mixed_int hv P).const_mul (2*l^2)
  have hab : Integrable (fun z => 2/3*l * D P v z - coeff l*l^2 * D P v z ^ 2) (joint v) := a.sub b
  refine ⟨hab.sub c, ?_⟩
  change (∫ z, 2/3*l * D P v z - coeff l*l^2 * D P v z ^ 2 - 2*l^2 * mixed P v z ∂joint v) = _
  rw [integral_sub hab c,integral_sub a b,integral_const_mul,integral_const_mul,
    integral_const_mul,D_mean hp hv,D_second hp hv]

lemma triple_contribution (hp : Odd p) (hv : 0 < v) (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    beta * (1 + 3 * ∫ z, contribution p v l z ∂joint v) ≤ ratio p := by
  have hp' := hp.pos
  have hr := linear_rule hp hv hl hu
  apply le_trans _ (capacity hp' hv hr (linear_meas _ _ _))
  apply mul_le_mul_of_nonneg_left _ beta_pos.le
  let F := contribution p v l
  have hf : Integrable F (joint v) := (contribution_integral (by positivity) hv l).1
  have hg : Integrable (fun z => F (cycle z)) (joint v) :=
    (cycle_joint hv).integrable_comp_of_integrable hf
  have hk : Integrable (fun z => F (cycle (cycle z))) (joint v) :=
    (cycle_joint hv).integrable_comp_of_integrable hg
  have a : Integrable (fun z => 1+F z) (joint v) := (integrable_const _).add hf
  have b : Integrable (fun z => 1+F z+F (cycle z)) (joint v) := a.add hg
  have c : Integrable (fun z => 1+F z+F (cycle z)+F (cycle (cycle z))) (joint v) := b.add hk
  apply le_trans _ (integral_mono c (tilt_int hr (linear_meas _ _ _) (linear_upper hv hl _)) ?_)
  · rw [integral_add b hk, integral_add a hg, integral_add (integrable_const _) hf,
      integral_const,probReal_univ,one_smul,cyclic hv (fun z => F (cycle z)),cyclic hv F]
    unfold F
    linarith
  · intro z
    simp only [F,contribution,cycle_thrice]
    exact expand_three hl hu (D_bound hv _ _) (D_bound hv _ _) (D_bound hv _ _)

def profile (b : ℝ) := 12-54*coeff (6*b)*(1+b^4)

theorem estimate (hp : Odd p) (hv : 0 < v) (hu : 6 * decay v ≤ 1/4) :
    beta + beta * decay v ^ 2 *
      (profile (decay v)*overlap p v - 216*(2*p)^2*cap p v) ≤ ratio p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h := triple_contribution hp hv (by have := decay_pos v; positivity) hu
  rw [(contribution_integral hp' hv _).2] at h
  have hb := beta_pos
  apply le_trans _ h
  unfold profile
  linarith only [mul_le_mul_of_nonneg_left (mixed_mean hp' hv) (by positivity : 0 ≤ beta*decay v^2)]

end Corners.Gauss
