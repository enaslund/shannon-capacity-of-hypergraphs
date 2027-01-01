module

public import TorusNote.Layer
public import Shannon.Behrend

@[expose] public section

/-!
## The integer bound before optimization

Mathlib's interval is [0,N), a translate of {1,…,N}.
-/

noncomputable section
namespace TorusNote
open Shannon MeasureTheory

theorem finite_integer_bound {d q k N : ℕ} {S : Set (Torus d)}
    (hd : 0 < d) (hq : 0 < q) (hS : MeasurableSet S) (h : Lifts q S)
    (hk : 0 < k) (hN : 0 < N) :
    (N:ℝ) * rate S ^ (k*d) / (1 + 16 * (↑(k*d):ℝ) * (N:ℝ) ^ (2 / (↑(k*d):ℝ))) ≤
      rothNumberNat N := by
  have hv : rate S ^ (k*d) = volume.real (tensor k S) := by
    rw [tensor_volume k hS,Nat.mul_comm,pow_mul,rate_pow hd]
  have he : (N:ℝ) ^ (2 / (↑(k*d):ℝ)) = ((N:ℝ) ^ (↑(k*d) : ℝ)⁻¹)^2 := by
    rw [div_eq_mul_inv,mul_comm,← Nat.cast_ofNat (n := 2),Real.rpow_mul_natCast (by positivity)]
  rw [hv,he,div_le_iff₀ (by positivity),mul_comm (rothNumberNat N : ℝ)]
  exact behrend_finite (Nat.mul_pos hk hd) hq (tensor_measurable k hS) (h.tensor k) hN

end TorusNote
