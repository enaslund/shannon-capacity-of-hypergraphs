module
public import Shannon.AdmForms
public import Shannon.Nested

@[expose] public section
/-!
# Unweighted bounds and transfer from sunflowers to capsets

The two marked sides in the seven-coordinate construction have weights
at least (192,160). Adding (0,32) allows us to compare their prices with
the uniform binary price. The same binary slope prices the center.
-/
namespace Shannon.Adm
open Tensor

/-- One square substitution gives the lower bound √(2+√2). -/
theorem square_floor : 2 + Real.sqrt 2 ≤ capacity (Ak 2) ^ 2 := by
  obtain ⟨V⟩ := global_exists adm
  have hp : 0 < capacity (Ak 2) := by linarith [baseline]
  have L := square_form V (lower_end V) (lower_unit V)
    (upper_unit V hp le_rfl) (by norm_num) (by norm_num)
    1 1 1 zero_lt_one zero_lt_one zero_lt_one
  rw [exact_unit] at L
  have t : Real.sqrt 2 ≤ 1/(2*lam V) + lam V := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (mul_pos (by norm_num) (lam_pos V))]
    nlinarith [sq_nonneg (lam V - Real.sqrt 2/2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h := mul_le_mul_of_nonneg_right L hp.le
  simp only [mul_one,zero_mul,add_zero,one_mul] at h
  simp only [add_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at h
  linarith

end Shannon.Adm

namespace Shannon.CapFull
open Tensor Target

/-- Removing 32 from the second weight loses at most 32 in price. -/
theorem arm_lower (V : Global cap) {v : ℝ} (hv : 160 ≤ v) :
    192 * S V 1 1 - 32 ≤ S V (u V) v := by
  have hu := (ordinary_bounds V).1
  have h₁ : S V 192 192 ≤ S V (u V) v + S V 0 32 := by
    apply ordered.combine V
    · intro j
      fin_cases j <;> simp <;> linarith
    · intro j
      fin_cases j <;> norm_num
    intro j
    fin_cases j <;> simp <;> linarith
  have h₂ : S V 0 32 ≤ 32 :=
    (ordered.upper V (w := ![0,32]) (by intro j; fin_cases j <;> norm_num)).trans
      (by norm_num [Fin.sum_univ_two])
  rw [S_scale V 192 192 (by norm_num) (by norm_num), div_self (by norm_num)] at h₁
  linarith

/-- If the slope exceeds r − 1, the extra arm price covers the loss at the center. -/
private theorem price {r y s : ℝ} (hr : 1.5 ≤ r) (hy : r ≤ y)
    (hs : 1/2 ≤ s) (hsy : 1 + s ≤ y) :
    192*r - 32 + 6/(r-1) ≤ 12/(2*s) + (192*y - 32) := by
  have hr' : 0 < r-1 := by linarith
  have hs' : 0 < 2*s := by linarith
  have hp : 1/2 ≤ (r-1)*(2*s) := by
    nlinarith [mul_nonneg (show 0 ≤ r - 1.5 by linarith) (show 0 ≤ 2*s-1 by linarith)]
  have hb : 6/(r-1) - 12/(2*s) ≤ 192*(y-r) := by
    rw [div_sub_div _ _ hr'.ne' hs'.ne', div_le_iff₀ (mul_pos hr' hs')]
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hy), hy, hsy]
  linarith

/-- Transfer any sunflower bound from 3/2 up through the seven-coordinate construction. -/
theorem transfer (r : ℝ) (hr : 1.5 ≤ r) (h : r ≤ capacity S2) :
    192*r - 32 + 6/(r-1) ≤ capacity C3 ^ 7 := by
  obtain ⟨V⟩ := global_exists cap
  have L := endpointLaws V
  let s := Six.EndpointLaws.slope (S V)
  have hs : 1/2 ≤ s := L.slope_lower
  have hsy : 1 + s ≤ S V 1 1 := by
    simpa [s] using L.sun_estimate 1 1 zero_le_one zero_le_one
  have hy := h.trans (Binary.dominate V)
  rw [← section_one] at hy
  have l : 192 * S V 1 1 - 32 ≤ Nested.zP V := arm_lower V (Nested.vP_bounds V).1
  have m : 192 * S V 1 1 - 32 ≤ Nested.zM V := arm_lower V (v := 160) le_rfl
  let z := (Nested.zP V + Nested.zM V)/2
  have main : 12/(2*s) + z ≤ capacity C3 ^ 7 :=
    (L.signed_estimate 12 z (by norm_num) (by unfold z; linarith)).trans
      ((L.average 12 _ _ (by norm_num) (by linarith) (by linarith)).trans (Nested.seven V))
  have p := price hr hy hs hsy
  unfold z at main
  linarith

/-- Specialization at the unconditional binary lower bound. -/
theorem elementary : 268 ≤ capacity C3 ^ 7 := by
  have h := transfer 1.5 le_rfl Adm.sunflower_floor
  norm_num at h
  exact h

end Shannon.CapFull
