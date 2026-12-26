module

public import Shannon.CapRates
public import Shannon.ActiveContext
public import Shannon.CapFull

@[expose] public section

/-!
# The capset lower bound

The same valuation supplies the binary profile, the nested construction,
all the prescribed linear maps and the signed edge estimate. In particular
the rare-letter price and the rank fraction hold simultaneously.
-/
namespace Shannon
open Tensor Target Flags
attribute [local instance] Shannon.Flags.wordModule

namespace CapFull

theorem exists_rates (sun : 1.5833 ≤ capacity S2) (V : Global cap) {h x : ℝ → ℝ}
    (m : MinProfile (Binary.s V) h x) (hi : capacity C3 ≤ 2.24222) :
    ∃ k η, k ∈ Set.Icc (0.0956:ℝ) 0.25 ∧ η ∈ Set.Icc (0.35:ℝ) 1 ∧
      CapShell.Layers V η ∧ Rare k η h ∧ (tailA:ℝ)*v9 V k + ↑tailB ≤ η :=
  rates_of_context sun V m hi (fun ι _ => Layer.Active.context V (ι → F))

end CapFull

theorem capsetBits_le (sun : 1.5833 ≤ capacity S2) (hi : capacity C3 ≤ 2.24222)
    (w : List Ledger.Row) : (capsetBits w : ℝ) ≤ rightBound (capacity C3) :=
  capset_of_rates w hi (CapFull.exists_rates sun)

end Shannon
