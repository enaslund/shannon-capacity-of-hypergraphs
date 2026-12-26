module

public import Shannon.Accumulator

@[expose] public section

namespace Shannon.Ledger
open Set

def lower (n : ℕ) (z : ℤ) : ℚ :=
  (z:ℚ) / (Logarithm.scale * (D:ℚ) * K) - n * (41 / (2 * (K:ℚ)))

def passes (t : ℚ) (m : Map) : Bool :=
  let xs := inputs m
  match Sweep.check D K xs with
  | some z => decide (t ≤ lower xs.length z)
  | none => false

theorem passes_sound {h x : ℝ → ℝ} (P : ProfileInequalities h x)
    {t : ℚ} {m : Map} (ok : passes t m = true) :
    (t:ℝ) ≤ mapValue h x m := by
  unfold passes at ok
  dsimp only at ok
  split at ok
  next z he =>
    rw [decide_eq_true_eq] at ok
    have ht := (Rat.cast_le (K := ℝ)).mpr ok
    unfold lower at ht
    push_cast at ht
    exact ht.trans (Sweep.check_sound P he)
  next => contradiction

end Shannon.Ledger
