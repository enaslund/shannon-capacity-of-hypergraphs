module

public import Shannon.CapFullWire

@[expose] public section

/-!
# Scalar comparisons for the prescribed ranks

The projected signed source pays independently for the omitted point.
The slope and mixed-product rows use the same returned fraction.
-/
namespace Shannon.CapFull
open Tensor (Global)
open Target Ledger CapPrice

variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ} {k η : ℝ}

theorem projected_ok (G : Good V h x φ) (h₀ : 0 < H V k)
    (h₁ : φ 2 = rightBound (H V k)) (h₂ : φ 3 = rightBound (M V k))
    (t : ProductInput) : value φ (projected t) ≤ 0 := by
  have A := localRun_sound V t.atPos t.term t.prog _ _ _ G (slot h₀ h₁)
  have b := (qlog_ok G.zero (by norm_num : (0:ℚ) < 1-1/128)).mul A
  have c := qlog_ok G.zero (by norm_num : (0:ℚ) < 12/128)
  apply residual_ok (join_ok G.zero 0.997773508 b c)
  rw [h₂,M,add_comm]
  push_cast
  rfl

private theorem tail_pos (j : ℕ) : 0 < (tail j).1 ∧ 0 < (tail j).2 := by
  induction j with
  | zero => norm_num [tail]
  | succ j ih =>
    have h : 0 < 1 - (1:ℚ)/2^(j+10) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr
        (one_lt_pow₀ (by norm_num) (by omega)))
    obtain ⟨h₁,h₂⟩ := ih
    simp only [tail]
    constructor <;> positivity

theorem tail_ok {w : ℝ} (z : φ 0 = 1) (hp : 0 < w)
    (ht : (tailA:ℝ)*w + (tailB:ℝ) ≤ η)
    (h₁ : φ 2 = rightBound w) (h₂ : φ 3 = rightBound η) :
    value φ tailRow ≤ 0 := by
  have h₀ : 0 < 1-(1:ℚ)/2^33 := by norm_num
  have a := qlog_ok z (show 0 < tailA from mul_pos h₀ (tail_pos 23).1)
  have b := qlog_ok z (show 0 < tailB from mul_pos h₀ (tail_pos 23).2)
  have c := join_ok z 0.999998457122 (a.mul (slot hp h₁)) b
  exact residual_ok ⟨c.1.trans_le ht,c.2.trans (div_le_div_of_nonneg_right
    (Real.log_le_log c.1 ht) (Real.log_pos (by norm_num)).le)⟩ h₂

theorem slope_ok (G : Good V h x φ) (ht : φ 1 = rightBound (capacity C3))
    (he : φ 2 = rightBound η) (hk : φ 3 = rightBound k) (hr : Rare k η h) :
    value φ slope ≤ 0 := by
  let i := 926293859649
  have p : 0 < frac i := by unfold frac i; positivity
  have a := (qlog_ok G.zero (div_pos p (by norm_num : (0:ℚ) < 2.7182818286))).2
  have b := (qlog_ok G.zero (by norm_num : (0:ℚ) < 1/3)).2
  have c : (frac i:ℝ) = freq i := cast_frac i
  have d : 0 < freq i := by rw [← c]; exact Rat.cast_pos.mpr p
  rw [Rat.cast_div,c] at a
  push_cast at a b
  rw [rightBound,show ((1:ℝ) / 3) = 3⁻¹ by rw [one_div],Real.log_inv,neg_div,← rightBound] at b
  have u := add_le_add (add_le_add (le_refl (rightBound η)) a)
    (div_le_div_of_nonneg_right
      (add_le_add (le_refl (rightBound (capacity C3) + h (freq i))) b) d.le)
  change value φ (CapPrice.residual (add (add (unit 2) (qlog (frac i / 2.7182818286)))
    (scale (frac i)⁻¹ (add (add (unit 1) (unit (2*i+10))) (qlog (1/3))))) 3) ≤ 0
  simp only [CapPrice.residual,value_add,value_unit,value_scale,he,hk,ht,G.hval,
    Rat.cast_inv,Rat.cast_neg,Rat.cast_one,c,inv_mul_eq_div,neg_one_mul,← sub_eq_add_neg]
  apply sub_nonpos.mpr
  unfold Rare at hr
  exact le_trans u (by simpa only [i,sub_eq_add_neg] using hr)

end Shannon.CapFull
