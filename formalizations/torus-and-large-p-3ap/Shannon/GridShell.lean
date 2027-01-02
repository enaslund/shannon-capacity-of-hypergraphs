module

public import Shannon.Shell

@[expose] public section

/-!
# A quantitative transfer at every multiple of the witness dimension

Slice the energy before sampling the grid. The resulting polynomial
factor is linear in the dimension, independently of the alphabet size.
-/

namespace Shannon
open MeasureTheory

variable {m d q : ℕ} [NeZero m]

private lemma grid_spacing (a : ZMod m) (h : ‖ZMod.toAddCircle a‖ < 1/(m:ℝ)) :
    ZMod.toAddCircle a = 0 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  apply norm_eq_zero.mp
  rw [ZMod.toAddCircle_apply,AddCircle.norm_eq,inv_one,one_mul,mul_one] at h ⊢
  let k := round ((a.val:ℝ)/m)
  rw [show (a.val:ℝ)/m - k = (a.val - (k:ℝ)*m)/m by
    rw [sub_div,mul_div_cancel_right₀ _ hm.ne'],abs_div,abs_of_pos hm] at h ⊢
  have hi : |(a.val:ℤ) - k*m| < 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hm).mp h
  have e : (a.val:ℤ) - k*m = 0 := by rw [abs_lt] at hi; omega
  have er : (a.val:ℝ) - (k:ℝ)*m = 0 := by exact_mod_cast e
  rw [er,abs_zero,zero_div]

lemma SmallSteps.grid {A : Set (Torus d)} (h : SmallSteps q (1/(m:ℝ)) A)
    (hc : q.Coprime m) (t : Torus d) : ThreeAPFree (grid (m := m) t ⁻¹' A) := by
  intro x hx y hy z hz e
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  have hs := (pi_norm_lt_iff (by positivity : (0:ℝ) < 1/m)).mp
    (h hx hy hz (grid_ap t e))
  apply grid_cancel hc t
  rw [← sub_eq_zero,← smul_sub]
  funext i
  have hi := hs i
  simp only [Pi.smul_apply,Pi.sub_apply,Shannon.grid,add_sub_add_right_eq_sub,← map_sub,
    ← map_nsmul] at hi ⊢
  exact grid_spacing _ hi

theorem Lifts.grid_size {E : Set (Torus d)} (h : Lifts q E) (hc : q.Coprime m)
    (he : MeasurableSet E) (n : ℕ) :
    ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
      ((m:ℝ)^d * volume.real E)^n ≤ (1 + (n:ℝ)*d*m^2) * S.ncard := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  obtain ⟨K,_,hK,hv,hs⟩ := (h.tensor n).shell (tensor_measurable n he)
    (by positivity : (0:ℝ) < 1/m)
  obtain ⟨t,s,ht,hn⟩ := sample_grid m hK
  refine ⟨s,s.finite_toSet,(hs.grid hc t).mono (fun _ hx => ht _ hx),?_⟩
  rw [tensor_volume n he,div_pow,one_pow,one_div,div_inv_eq_mul,Nat.cast_mul] at hv
  rw [Set.ncard_coe_finset,mul_pow,← pow_mul,mul_comm d n]
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (m:ℝ)^(n*d))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end Shannon
