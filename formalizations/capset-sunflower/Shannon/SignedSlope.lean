module

public import Shannon.SignedProduct
public import Shannon.WaveScore

@[expose] public section

/-!
# Finite tests for two signed slopes

For a signed slope σ and arm weight h we have A(1,h,h) ≤ h exp(σ/h).
Choose h = 320σ so the exponential has a constant argument. Its Taylor
bound gives a linear inequality in σ, valid for every positive slope.
-/

namespace Shannon.Axial.Wave
open Tensor Target Tangent

private lemma signed_test (V : Global cap) :
    A V 1 (320 * rate V) (320 * rate V) * (639 / 205120) ≤ rate V := by
  have hσ : 0 < rate V := lt_of_lt_of_le (by norm_num) (rate_lower V)
  have h := signed_exp V zero_lt_one (show 0 < 320 * rate V by positivity)
  rw [show rate V * (1 / (320 * rate V)) = 1 / 320 by field_simp] at h
  have e := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 320) (by norm_num) (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ, Nat.factorial] at e
  linarith only [h, mul_le_mul_of_nonneg_left e hσ.le, hσ]

def slopeRow (b : Book) (p : Masks.Program) : Price :=
  Masks.run b p (N 320 * b.direct 1) * Price.fixed 639 205120 *
    b.inverse 1

theorem slopeRow_ok (b : Book) (M : Market) (p : Masks.Program) :
    M.Valid b (slopeRow b p) 1 := by
  have arm := (M.literal b 320).mul (M.coeff b)
  have c : M.Valid b (Price.fixed 639 205120) (639 / 205120) := by
    simpa using M.rational b 639 205120
  have h := ((Masks.run_ok b M p arm).mul c).mono (signed_test M.V)
  exact (h.mul (M.inverse b 1)).mono (mul_inv_cancel₀ h.pos.ne').le

/-- Put μ = A(1,3,3) − 3. We have μ ≥ 4/5, so enlarging both arms to
15μ/4 costs at most 15μ/4 − 3. This makes the right side a multiple of μ. -/
private lemma secant_test (V : Global cap) (hΓ : capacity C3 ≤ 9 / 4) :
    A V 1 (15 / 4 * secant V) (15 / 4 * secant V) * (4 / 19) ≤ secant V := by
  have h := rate_of_two V (by norm_num) ((two V).trans hΓ)
  have hd : 0 ≤ 15 / 4 * secant V - 3 := by linarith [(secant_bounds V).1]
  have u : A V 1 (15 / 4 * secant V) (15 / 4 * secant V) ≤
      1 * A V 1 3 3 + (15 / 4 * secant V - 3) * A V 0 1 1 := by
    apply signed.mix V _ _ zero_le_one hd
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num
  linarith only [u, mul_le_of_le_one_right hd (signed_endpoint V),
    show secant V = A V 1 3 3 - 3 from rfl]

def secantRow (b : Book) (p : Masks.Program) : Price :=
  Masks.run b p (Price.fixed 15 4 * b.direct secantKey) * Price.fixed 4 19 *
    b.inverse secantKey

theorem secantRow_ok (b : Book) (M : Market) (p : Masks.Program) :
    M.Valid b (secantRow b p) 1 := by
  have d := M.toPanel.direct b secantKey
  have g := M.toPanel.inverse b secantKey
  rw [M.secant_value] at d g
  have a := (M.rational b 15 4).mul d
  have f := (Masks.run_ok b M p a).mul (M.rational b 4 19)
  have r := f.mono (v := secant M.V) (by push_cast; exact secant_test M.V M.hΓ)
  exact (r.mul g).mono (mul_inv_cancel₀ r.pos.ne').le

end Shannon.Axial.Wave
