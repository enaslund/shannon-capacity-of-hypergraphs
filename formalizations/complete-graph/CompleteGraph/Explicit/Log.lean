module

public import CompleteGraph.Explicit.Mixed
public import CompleteGraph.Explicit.Tail
public import CompleteGraph.LogBounds

@[expose] public section

/-!
# Explicit logarithmic correction terms for all n ≥ 4
-/

noncomputable section
namespace Shannon.Complete
open Real Filter

namespace Trial.Table.Explicit

lemma log_lower {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : r ≤ 2.4999) :
    0.4055 ≤ log ((n:ℝ)-r) := by
  have a : (4:ℝ) ≤ n := by exact_mod_cast hn
  have e := LogBounds.lower 15001 10000 405500000000000 (by decide +kernel)
  norm_num at e
  exact le_trans (by linarith only [e] : 0.4055 ≤ log ((15001:ℝ)/10000))
    (log_le_log (by norm_num) (by linarith only [a,hr]))

end Trial.Table.Explicit

open Trial.Table.Explicit

/-- A finite version of the unequal-price limiting construction. -/
theorem cube_log {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 < ((n:ℝ)-2.4999) *
      (41.852738837631 + 1.518773872/(log ((n:ℝ)-2.4999)-0.327708)) :=
  Tail.bound hn (log_lower hn le_rfl)

/-- This second choice is particularly useful at intermediate sizes. -/
theorem cube_middle {n : ℕ} (hn : 4 ≤ n) :
    k n ^ 3 < ((n:ℝ)-2.489) *
      (41.883706775 + 0.992067381/(log ((n:ℝ)-2.489)-0.287771)) :=
  Mixed.bound hn (log_lower hn (by norm_num))

/-- An explicit cutoff for any desired coefficient above the limiting one. -/
theorem cube_cutoff {n : ℕ} (hn : 4 ≤ n) {L : ℝ} (hL : 41.852738837631 < L)
    (h : 0.327708 + 1.518773872/(L-41.852738837631) ≤ log ((n:ℝ)-2.4999)) :
    k n ^ 3 < L*((n:ℝ)-2.4999) := by
  have a : (4:ℝ) ≤ n := by exact_mod_cast hn
  have b := log_lower hn (le_refl (2.4999:ℝ))
  refine (cube_log hn).trans_le ?_
  rw [mul_comm L]
  apply mul_le_mul_of_nonneg_left _ (by linarith only [a])
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith only [b])]
  have e := (div_le_iff₀ (sub_pos.mpr hL)).mp (le_sub_iff_add_le'.mpr h)
  linarith only [e]

theorem cube_eventually_of_lt {L : ℝ} (hL : 41.852738837631 < L) :
    ∀ᶠ n : ℕ in atTop, k n ^ 3 < L*((n:ℝ)-2.4999) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)-2.4999)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-2.4999) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 4,
    h.eventually (eventually_ge_atTop (0.327708 + 1.518773872/(L-41.852738837631)))]
    with n hn he
  exact cube_cutoff hn hL he

end Shannon.Complete
