module

public import SevaLev.Bounds

/-!
# Lower bounds for Seva Lev's problem

The ten masks give both a 112-point cap and a binary substitution.
The last comparisons take larger capset bounds as explicit hypotheses.
-/

public section
namespace Shannon
open Lev Filter Topology

/-! ## Capacity and finite transfers -/

/-- The eight-coordinate transfer at the actual capset capacity. -/
theorem seva_lev_transfer : 189 * capacity C3 ^ 3 ≤ capacity L3 ^ 8 :=
  Lev.eight

/-- The eight-coordinate transfer for all block counts, including zero. -/
theorem seva_lev_finite (n : ℕ) :
    189 ^ n * capNumber (2*n) * capNumber n ≤ levNumber (8*n) := by
  simpa only [Lev.size_lev, Lev.size_cap] using Lev.finite n

/-- Choose any two capsets, including empty sets. The set of encoded
words has exactly the size given by the block formula. -/
theorem seva_lev_blocks {n : ℕ} {U : Set (Fin (2*n) → ZMod 3)} {W : Set (Fin n → ZMod 3)}
    (hu : ThreeAPFree U) (hw : ThreeAPFree W) :
    ∃ s : Set (Fin (8*n) → ZMod 3), LevFree s ∧ s.ncard = 189^n * U.ncard * W.ncard :=
  Lev.blocks hu hw

/-- The capacity consequence of the pair-sum construction. -/
theorem seva_lev_pair_transfer : 3 * capacity C3 ≤ capacity L3 ^ 2 :=
  Lev.two

/-- The elementary transfer by pair sums. -/
theorem seva_lev_pair_finite (n : ℕ) : 3 ^ n * capNumber n ≤ levNumber (2*n) := by
  simpa only [Lev.size_lev, Lev.size_cap] using Lev.finite_two n

/-- A code indexes a set that avoids progressions of nonzero binary difference. -/
theorem isCode_iff_levFree {ι : Type} {n : ℕ} (w : ι → Fin n → ZMod 3) :
    IsCode L3 w ↔ Function.Injective w ∧ LevFree (Set.range w) :=
  Lev.isCode_iff w

/-- The nth roots of the extremal set sizes converge to the capacity. -/
theorem seva_lev_growth :
    Tendsto (fun n : ℕ => (levNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity L3)) :=
  Lev.growth

/-! ## Weighted binary substitution -/

/-- The two alternatives in the weighted transfer, valid at every positive weight. -/
theorem seva_lev_sunflower {z : ℝ} (hz : 0 < z) :
    min ((27 * capacity C3 ^ 3 * (6 * sunflower 1 z + 1)) ^ (8⁻¹ : ℝ))
        ((9 * capacity C3 ^ 2 * (1 + 2 * sunflower 1 z / z)) ^ (6⁻¹ : ℝ)) ≤
      capacity L3 :=
  Lev.weighted_root hz

/-- Ten pairwise intersecting triples on six points with no sunflower. -/
theorem seva_lev_ten_words : ∃ w : Fin 10 → Fin 6 → Fin 2, IsCode S2 w ∧
    (∀ i, (∑ j, (w i j).val) = 3) ∧ ∀ i j, ∃ a, w i a = 1 ∧ w j a = 1 :=
  Lev.Design.ten_words

/-- Substitution of the ten masks into six positions. -/
theorem seva_lev_ten_masks {z : ℝ} (hz : 0 < z) :
    sunflower 1 (10*z^3) ≤ sunflower 1 z ^ 6 :=
  Lev.masks hz

/-- The 998 expanded words are independent and have the stated weight enumerator. -/
theorem seva_lev_design_words : ∃ w : Fin 998 → Fin 18 → Fin 2, IsCode S2 w ∧ ∀ z : ℝ,
    (∑ i, ∏ j, ![1,z] (w i j)) = 786*z^14 + 212*z^12 :=
  Lev.Design.design_words

/-- The eighteen coordinates obtained by splitting six of the twelve positions. -/
theorem seva_lev_expanded_design {z : ℝ} (hz : 0 < z) :
    786*z^14 + 212*z^12 ≤ sunflower 1 z ^ 18 :=
  Lev.expanded hz

/-- Four iterations of the ten masks. -/
theorem seva_lev_four_rounds {z : ℝ} (hz : 0 < z) :
    10^40*z^81 ≤ sunflower 1 z ^ 1296 :=
  Lev.fourth hz

/-- Three iterations followed by the expanded design. -/
theorem seva_lev_combined {z : ℝ} (hz : 0 < z) :
    786*(10^13*z^27)^14 + 212*(10^13*z^27)^12 ≤ sunflower 1 z ^ 3888 :=
  Lev.heights hz

/-- A sufficient condition for a strict lower bound using only rational operations
on a capset bound and two positive parameters. -/
theorem seva_lev_design_transfer {c k z t : ℝ}
    (hc : 0 < c) (hC : c ≤ capacity C3) (hk : 0 < k) (hz : 0 < z)
    (a : t^8 < 27*c^3*(6*k+1)) (b : t^6 < 9*c^2*(1+2*k/z))
    (h : k^3888 ≤ 786*(10^13*z^27)^14 + 212*(10^13*z^27)^12) :
    t < capacity L3 :=
  Lev.design_threshold hc hC hk hz a b h

/-! ## Unconditional bounds -/

/-- The six-dimensional cap used in the unconditional estimate. -/
theorem seva_lev_hill : 112 ≤ capNumber 6 := by
  simpa only [Lev.size_cap] using Lev.Hill.points

/-- The expanded design with the six-dimensional cap. -/
theorem seva_lev_unconditional : 2.58729124 < capacity L3 :=
  Lev.unconditional

/-- In every sufficiently large dimension one can take more than 2.58729124ⁿ points. -/
theorem large_seva_lev_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), LevFree s ∧
      (2.58729124 : ℝ) ^ n < s.ncard :=
  Lev.large_sets (by norm_num) seva_lev_unconditional

/-! ## Numerical bounds with explicit capset inputs -/

/-- The eight-coordinate comparison with a rounded capset input. -/
theorem seva_lev_basic_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60791299 < capacity L3 :=
  Lev.basic_input h

/-- The ten-mask comparison at the same input. -/
theorem seva_lev_ten_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60879463 < capacity L3 :=
  Lev.mask_input h

/-- The expanded design with the shorter capset input. -/
theorem seva_lev_design_short (h : 2.24540232 ≤ capacity C3) :
    2.60900157 < capacity L3 :=
  Lev.design_short h

/-- The expanded-design comparison at the same input. -/
theorem seva_lev_design_decimal (h : 2.2454031561 ≤ capacity C3) :
    2.60900193 < capacity L3 :=
  Lev.design_input h

/-- The stronger capset input gives sets of this size in all sufficiently large dimensions. -/
theorem large_seva_lev_free_of_cap (h : 2.2454031561 ≤ capacity C3) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 3), LevFree s ∧
      (2.60900193 : ℝ) ^ n < s.ncard :=
  Lev.large_sets (by norm_num) (seva_lev_design_decimal h)

end Shannon
