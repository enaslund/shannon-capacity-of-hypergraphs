module

public import Z4ThreeTerm.OrderedData
public import Z4ThreeTerm.Witness

/-!
# From the two constructions to the growth rate

A fixed loss disappears at any smaller positive rate. The same argument
with a linear loss gives the rate of the ordered construction.
-/

public section

namespace Z4ThreeTerm
open Filter

theorem Rec.Pays.le_T {t : ℝ} (h : Rec.Pays (Rec.Cube 1) t) : t ≤ T := by
  by_contra! ht
  obtain ⟨n, hn, s, hs, hsize⟩ := ((eventually_gt_atTop 0).and (h.eventual T_pos ht)).exists
  exact hsize.not_ge ((Nat.cast_le.mpr hs.card_le).trans (size_le_pow hn))

theorem threshold : 3.027886516939529631716935613535 < Rec.Numbers.outer.goal := by
  norm_num [Rec.Outer.goal, Rec.Numbers.outer, Rec.Numbers.table9, Rec.Q]

theorem Ordered.rate : (6980 : ℝ) ≤ T ^ 8 := by
  by_contra! h
  obtain ⟨m, hm, gap⟩ := ((eventually_gt_atTop 0).and
    (Rec.absorb (pow_pos T_pos 8) h (show (0 : ℝ) < 118 by norm_num) 1)).exists
  have count' : (6980 : ℝ) ^ m ≤ (m * 118 + 1 : ℝ) * r (m * 8) := by
    exact_mod_cast count m
  apply gap.not_ge
  rw [pow_one, ← pow_mul, mul_comm 8 m]
  refine count'.trans (mul_le_mul ?_ (size_le_pow (by omega)) (by positivity) (by positivity))
  linarith

end Z4ThreeTerm
