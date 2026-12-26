module

public import Shannon.CapFullRange

@[expose] public section

/-!
# Charging residual coefficients to interval endpoints
-/
noncomputable section
namespace Shannon.CapFull
open Tensor (Global)
open Target Ledger

variable (V : Global cap) {k η : ℝ}
variable (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25) (he : η ∈ Set.Icc (0.35:ℝ) 1)
    (hi : capacity C3 ≤ 2.24222)
include hk he hi

theorem positive (j : ℕ) : 0 < scalar V k η j := by
  have h := within V hk he hi j
  unfold Within at h
  obtain ⟨_,_,_,a,_,b,_⟩ := h
  exact lt_of_lt_of_le (by norm_num) (a.trans b)

theorem price_bounds (j : ℕ) : |price V k η j| ≤ 40 := by
  have h := within V hk he hi j
  unfold Within at h
  obtain ⟨_,_,_,a,b,l,u⟩ := h
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hu := Real.log_le_log (positive V hk he hi j)
    ((u.trans b).trans (by norm_num : (10:ℝ)^8 ≤ 2^40))
  have hl := Real.log_le_log (by norm_num : 0 < ((2:ℝ)^40)⁻¹)
    (le_trans (by norm_num : ((2:ℝ)^40)⁻¹ ≤ 0.01) (a.trans l))
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hl
  rw [abs_le,price,rightBound]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hl]), (div_le_iff₀ hp).mpr hu⟩

omit hk he hi in
private theorem end_le {φ : ℕ → ℝ} (z : φ 0 = 1) {x : ℝ} (p : φ 2 = rightBound x)
    {a b d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hl : (a:ℝ)/d ≤ x) (hu : x ≤ (b:ℝ)/d) (low : Bool)
    {q r : ℚ} (hq : (q:ℝ) ≤ rightBound ((a:ℝ)/d)) (hr : (r:ℝ) ≤ rightBound ((d:ℝ)/b)) :
    value φ (if low then CapPrice.residual (constQ q) 2
      else add (unit 2) (constQ r)) ≤ 0 := by
  have ha' : 0 < (a:ℝ)/d := by positivity
  have hx := ha'.trans_le hl
  have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  cases low
  · change value φ (add (unit 2) (constQ r)) ≤ 0
    rw [show (d:ℝ)/b = ((b:ℝ)/d)⁻¹ by rw [inv_div],rightBound,Real.log_inv,neg_div] at hr
    rw [value_add,value_unit,p,value_constQ z,rightBound]
    have h := div_le_div_of_nonneg_right (Real.log_le_log hx hu) h₂
    linarith only [hr,h]
  · change value φ (CapPrice.residual (constQ q) 2) ≤ 0
    refine CapPrice.residual_ok (a := x) (e := constQ q) ⟨hx,?_⟩ p
    rw [value_constQ z]
    exact hq.trans (div_le_div_of_nonneg_right (Real.log_le_log ha' hl) h₂)

theorem endpoint_ok {φ : ℕ → ℝ} (z : φ 0 = 1) (j : ℕ)
    (p : φ 2 = price V k η j) (low : Bool) : value φ (endpoint j low) ≤ 0 := by
  have h := within V hk he hi j
  unfold endpoint
  rcases e : box j with ⟨a,b,d⟩
  rw [e] at h
  obtain ⟨ha,hb,hd,_,_,hl,hu⟩ := h
  exact end_le (x := scalar V k η j) z p ha hd hl hu low
    (lg_le a d ha hd) (lg_le d b hd hb)

end Shannon.CapFull
