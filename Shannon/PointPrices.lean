module

public import Shannon.PointSquares
public import Shannon.CapGain

@[expose] public section

/-!
# Normalized binary point prices at the capset valuation

The two square estimates give the starting prices at dimension three.
In the estimate that retains the origin, the ordered price of the last
pair lies in the interval where the middle gain is available.
-/

namespace Shannon.CapFull

open Tensor Target

variable {V : Global cap} {k t : ℝ} {m : ℕ}

private lemma point_root {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbc : b ≤ c) (h : S V a c ≤ Points.price V 3 t ^ 2) :
    Real.sqrt (S V a b) / 8 ≤ Points.price V 3 t / 8 := by
  have hp : 0 ≤ Points.price V 3 t := zero_le_one.trans (Points.at_least_one V (by decide) t)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Real.sqrt_le_iff.mpr ⟨hp,(S_mono V a ha hb (hb.trans hbc) hbc).trans h⟩)

theorem point_zero (g : Gains V k) (hm : 3 ≤ m) :
    (P V)^[m-3] (L0 V k) ≤ Points.price V m 0 / 2^m := by
  have hk : 0 ≤ k := le_trans (by norm_num) g.box.1
  apply Points.iterate V hm le_rfl (by unfold L0; positivity)
  exact point_root (ordered.nonneg V _) (by positivity) g.two (Points.square_zero V)

theorem point_price (g : Gains V k) (hm : 3 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (P V)^[m-3] (L V k t) ≤ Points.price V m t / 2^m := by
  have hk : 0 ≤ k := le_trans (by norm_num) g.box.1
  have hw : 1 ≤ S V 1 t := ordered.lower V ![1,t] 0
  have h' : S V 1 t ≤ 2 := by
    refine (ordered.upper V (w := ![1,t]) (by intro i; fin_cases i <;> simp [ht])).trans ?_
    simp [Fin.sum_univ_succ]
    linarith
  have he : 0 ≤ S V 1 t := zero_le_one.trans hw
  apply Points.iterate V hm ht (by unfold L; positivity)
  exact point_root (ordered.nonneg V _) (by positivity) (g.middle _ hw h') (Points.square V ht)

end Shannon.CapFull
