module

public import F5Lines.Counts

/-!
# Four certified bonuses for the coarse alphabet

For m + 1 blocks of size 11t, the independent family has total weight
(m + 1) times the marked weight times the mth power of the plain weight.
The ambient alphabet includes one parity bit and m + 1 checksums.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Box
open scoped Classical

theorem bonus (V : Price) {a t m δ : ℕ} (hc : bonusCheck a t m δ = true) :
    Gain V (a/100) (δ/10^12) := by
  simp only [bonusCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hb := (layer t a 100).bound V m
  obtain ⟨hm, hp⟩ := counts a 100 t hc.1
  rw [hm, hp, ambient, V.prod, V.diag_eq, ZMod.card, V.pow_eq, V.pow_eq,
    ← pow_mul, mul_pow, ← pow_mul, ← mul_assoc] at hb
  push_cast at hb
  let n := t * 11 * (m+1)
  have he : (2:ℝ) * 11^(m+1) * (((a:ℝ)+200)*10^10 + δ)^n <
      ((m:ℝ)+1) * hits a 100 t * (plainMass a 100 t : ℝ) ^ m * (10^10)^n := by
    exact_mod_cast hc.2
  have h := he.trans_le (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [mul_assoc _ (V.v _ ^ _) _, ← mul_pow] at h
  have hh := lt_of_mul_lt_mul_left h (by positivity)
  have hn := mul_nonneg (V.nn (J a 100)) (show 0 ≤ (10:ℝ)^10 by norm_num)
  have ht : ((a:ℝ)+200)*10^10 + δ < V.v (J a 100)*10^10 := by
    by_contra! hu
    exact hh.not_ge (pow_le_pow_left₀ hn hu n)
  have hs := V.J_scale (a := (a:ℝ)/100) (b := 1) (r := 100) (by norm_num)
  rw [show (100:ℝ) * (a/100) = a by ring, mul_one] at hs
  unfold Gain
  linarith

set_option maxHeartbeats 4000000 in
theorem bonus₁ (V : Price) : Gain V ((815:ℕ)/100) ((938289813:ℕ)/10^12) :=
  bonus (t := 7) (m := 67) V (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem bonus₂ (V : Price) : Gain V ((887:ℕ)/100) ((930799580:ℕ)/10^12) :=
  bonus (t := 8) (m := 65) V (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem bonusOdd (V : Price) : Gain V ((825:ℕ)/100) ((936668068:ℕ)/10^12) :=
  bonus (t := 7) (m := 68) V (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem bonusEven (V : Price) : Gain V ((880:ℕ)/100) ((931103971:ℕ)/10^12) :=
  bonus (t := 8) (m := 65) V (by decide +kernel)

end Shannon.Lines.Mark
