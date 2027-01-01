module

public import F11.Weights

/-! Kernel verification of all integer conditions on the 51 rules. -/

@[expose] public section
namespace Shannon.F11.Flow

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem verified : Certificate reference 51 rules where
  small := by decide +kernel
  gain := by decide +kernel
  bound := by decide +kernel
  balance := by decide +kernel

end Shannon.F11.Flow
