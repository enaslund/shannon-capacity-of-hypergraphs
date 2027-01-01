module

public import F7.Match

/-! # Kernel checks of the three orders -/

@[expose] public section
namespace Shannon.Seven.Game

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

private theorem entries (g : Game) : (List.range g.count).all g.good := by
  cases g <;> decide +kernel

private theorem comparisons (g : Game) : g.verified (g.layout false) := by
  cases g <;> decide +kernel

theorem holds (M : Market) {X : ℕ → ℝ} (hX : ∀ i, 0 < X i) (g : Game) (b : Bool) :
    (g.rule b).Holds (prices M X) :=
  holds_of_checks M hX (entries g) (comparisons g) b

end Shannon.Seven.Game
