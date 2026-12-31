module

public import Shannon.SignedProduct
public import Shannon.WaveScore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# A finite price for the signed slope

The ordered contact of frequency 1/1000 and the capacity ceiling
localize the signed slope. On this interval the chord of the exponential
is bounded by a multiple of the slope. A signed comparison with large
arms can therefore be used as an additional row of the certificate.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent

private theorem lower (V : Global cap) (hc : capacity C3 ≤ 9/4) : 0.7992 ≤ rate V := by
  obtain ⟨u,hu⟩ := Contact.exists_at V (by norm_num : (0:ℝ) < 1/1000) (by norm_num)
  have g := (u.line (by norm_num : (0:ℝ) ≤ 2) zero_lt_one).trans ((two V).trans hc)
  have h : 1-u.p ≤ (1-u.p)/u.y :=
    (le_div_iff₀ u.yp).mpr (mul_le_of_le_one_right u.other.le u.y_le)
  have l : u.p/u.x ≤ 0.6255 := by linarith only [g,h,hu]
  have x := (div_le_iff₀ u.xp).mp l
  have y : 0.999 ≤ u.y := by linarith only [u.py,hu]
  have r := ((equalArms (W := V) (rate_line V)).step u).le_rate
  rw [hu] at r
  have e : u.y*u.v = u.x := mul_div_cancel₀ _ u.yp.ne'
  have z : u.y*(1-u.y) ≤ 0.000999 := by nlinarith
  have t := mul_le_mul_of_nonneg_right z (show 0 ≤ rate V by linarith [rate_lower V])
  linarith only [t,mul_le_mul_of_nonneg_left r u.yp.le,e,x,hu]

private lemma right_exp : Real.exp 1.12 ≤ 3.065 := by
  rw [show (1.12:ℝ) = 1 + 0.12 by norm_num,Real.exp_add]
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.12) (by norm_num)
    (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact (mul_le_mul Real.exp_one_lt_d9.le h (Real.exp_pos _).le (by norm_num)).trans
    (by norm_num)

private lemma left_exp : Real.exp (1.12 * 0.7992) ≤ 3.065 * 0.7992 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1.12 * 0.7992) (by norm_num)
    (by decide : 0 < 7)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith only [h]

private lemma chord {r : ℝ} (h₁ : 0.7992 ≤ r) (h₂ : r ≤ 1) :
    Real.exp (1.12 * r) ≤ 3.065 * r := by
  let a := (1-r) / 0.2008
  let b := (r-0.7992) / 0.2008
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h₁) (by norm_num)
  have ab : a + b = 1 := by unfold a b; ring
  have h := convexOn_exp.2 (Set.mem_univ (1.12 * 0.7992)) (Set.mem_univ 1.12) ha hb ab
  simp only [smul_eq_mul] at h
  rw [show a * (1.12 * 0.7992) + b * 1.12 = 1.12 * r by unfold a b; ring] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left left_exp ha)
    (mul_le_mul_of_nonneg_left right_exp hb)).trans ?_)
  unfold a b
  exact le_of_eq (by ring)

theorem signed_power (V : Global cap) (hc : capacity C3 ≤ 9/4) :
    (7/1600 * A V 1 (1600/7) (1600/7)) ^ 256 * (200/613) ≤ rate V := by
  have r := signed_exp V zero_lt_one (by norm_num : (0:ℝ) < 1600/7)
  have t := mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 7/1600 by norm_num)
  rw [← mul_assoc (7/1600:ℝ) (1600/7),show (7/1600:ℝ)*(1600/7)=1 by norm_num,one_mul] at t
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (signed.nonneg V _)) t 256
  rw [← Real.exp_nat_mul,show ((256:ℕ):ℝ)*(rate V*(1/(1600/7))) = 1.12 * rate V by ring] at h
  unfold A
  linarith only [h.trans (chord (lower V hc) (rate_le V))]

def slopeRow (b : Book) (p : Masks.Program) : Price :=
  (Price.fixed 7 1600 * Masks.run b p (Price.fixed 1600 7)) ^ 256 *
    Price.fixed 200 613 * Price.inverse (ref b) 1

theorem slopeRow_ok (b : Book) (M : Market) (p : Masks.Program) :
    M.Valid b (slopeRow b p) 1 := by
  have f : M.Valid b (Price.fixed 7 1600) (7/1600) := by
    simpa using M.fixed b (by decide : 0 < 7) (by decide : 0 < 1600)
  have g : M.Valid b (Price.fixed 1600 7) (1600/7) := by
    simpa using M.fixed b (by decide : 0 < 1600) (by decide : 0 < 7)
  have h : M.Valid b (Price.fixed 200 613) (200/613) := by
    simpa using M.fixed b (by decide : 0 < 200) (by decide : 0 < 613)
  have t := (((f.mul (Masks.run_ok b M p g)).pow 256).mul h).mono (signed_power M.V M.hΓ)
  exact (t.mul (M.inverse b 1)).mono (mul_inv_cancel₀ t.pos.ne').le

end Shannon.Axial.Wave
