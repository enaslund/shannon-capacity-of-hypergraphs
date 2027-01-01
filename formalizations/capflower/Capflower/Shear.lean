module

public import Capflower.Comparisons
public import Capflower.Cycle

@[expose] public section

/-!
# The additive shear

Read a capset letter and a bit by their sum modulo three. A fixed sum
has two independent representatives. The resulting estimate uses the
product in one valuation, which need not minimize both factors. The last inequality
keeps the capacity of the product on the right of the cubic bound.
-/

noncomputable section
namespace Shannon
open Tensor Target
local notation "Θ" => capacity

namespace Capflower
open Signed

theorem shear {T : Graph} (V : Global T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * V.val cf ≤ V.val cap * S V x y := by
  linarith only [mul_le_mul_of_nonneg_left (cycle_lift V) (add_nonneg hx hy.le),
    mul_le_mul_of_nonneg_left (cycle_weight V hx hy) (V.pos cap).le]

theorem equality (V : Global cap) (h : 3 * Θ CF = Θ C3 ^ 2) :
    S V 2 1 = Θ C3 := by
  have e := shear V (by norm_num : (0:ℝ) ≤ 2) zero_lt_one
  rw [exact_cap V] at e
  refine le_antisymm (Target.two V) (le_of_mul_le_mul_left ?_
    (zero_lt_one.trans_le (one_le_capacity C3_diag)))
  have he : Θ CF ≤ V.val cf := V.dominate cf (fun _ => rfl)
  linarith only [e,h,he]

private def joint := product cap (ordered.graph ![1,1] ⟨0,zero_lt_one⟩)

private lemma joint_mass : ∀ i, joint.val.mass i = 1 := by
  change ∀ i : Fin 3 × Fin 2, cap.val.mass i.1 * (![1,1] i.2 : ℝ).toNNReal = 1
  rintro ⟨i,j⟩
  fin_cases j <;> simp <;> exact cap_mass i

private lemma joint_value {T : Graph} (V : Global T) :
    V.val joint = V.val cap * S V 1 1 := by
  rw [S,ordered.eq V ⟨0,zero_lt_one⟩]
  exact V.multiply cap _ joint rfl

end Capflower

open Capflower

/-- One capset letter and one binary letter represent each label twice. -/
theorem capflower_product :
    2 * Θ CF ≤ Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) := by
  obtain ⟨V⟩ := global_exists joint
  change _ ≤ Θ joint.val.H
  rw [← V.exact_unweighted joint_mass,joint_value V]
  have h := shear V zero_le_one zero_lt_one
  rw [one_add_one_eq_two] at h
  exact (mul_le_mul_of_nonneg_left (V.dominate cf fun _ => rfl) (by norm_num : (0:ℝ) ≤ 2)).trans h

/-- The direct product dominates the product of the two capacities. -/
theorem capset_sunflower_product :
    Θ C3 * Θ S2 ≤ Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) := by
  obtain ⟨V⟩ := global_exists joint
  change _ ≤ Θ joint.val.H
  rw [← V.exact_unweighted joint_mass,joint_value V]
  exact mul_le_mul (cap_le V) (sun_le V)
    (zero_le_one.trans (one_le_capacity (by unfold S2; decide))) (V.pos cap).le

/-- The cubic retains the capacity of the product even if the two
individual capacities are attained by different valuations. -/
theorem capflower_joint_cubic :
    Θ (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2) +
      2 * Θ CF * Θ S2 * (Θ S2 - 1) ≤ Θ S2 * Θ CF ^ 3 := by
  obtain ⟨V⟩ := global_exists cf
  have h := V.dominate joint joint_mass
  rw [joint_value V] at h
  have hs : 1 ≤ Θ S2 := one_le_capacity (by unfold S2; decide)
  have hg : V.val cap ≤ 2 * V.val cf * Θ S2 :=
    (cap_le_twice V).trans (le_mul_of_one_le_right (by have := V.pos cf; positivity) hs)
  change Θ joint.val.H + _ ≤ _
  rw [← exact_cf V]
  linarith only [h, mul_le_mul_of_nonneg_left (cubic V) (zero_le_one.trans hs),
    mul_nonneg (sub_nonneg.mpr (sun_le V)) (sub_nonneg.mpr hg)]

end Shannon
