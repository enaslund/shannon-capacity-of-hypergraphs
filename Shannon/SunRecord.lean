module

public import Shannon.Sound

@[expose] public section

namespace Shannon
open Ledger

/-- The sunflower ledger has no auxiliary price charge. -/
def sunflowerBits (s : List Ledger.Row) : ℚ :=
  score (summarize (rows sunEntry s)) 0

theorem sunflowerBits_le (s : List Ledger.Row) :
    (sunflowerBits s : ℝ) ≤ rightBound (capacity S2) := by
  obtain ⟨V,h,x,_,E,M,P⟩ := Binary.exists_sunflower
  have hs := sun_valid s V h x M
  rw [← summary_eq, eval, E] at hs
  apply score_le P
  · exact div_nonneg (Real.log_nonneg (one_le_capacity (H := S2) (by unfold S2; decide)))
      (Real.log_pos (by norm_num)).le
  · push_cast
    linarith only [hs]

end Shannon
