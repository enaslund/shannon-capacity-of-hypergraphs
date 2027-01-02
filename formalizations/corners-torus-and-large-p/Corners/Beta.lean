module

public import Corners.Definitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace Corners

lemma beta_pos : 0 < beta := by unfold beta; positivity

lemma beta_le_one : beta ≤ 1 := by
  unfold beta
  rw [div_le_iff₀ (by norm_num)]
  norm_num [Real.sqrt_le_iff]

lemma beta_sq : beta^2 = 3/4 := by
  rw [beta,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

end Corners
