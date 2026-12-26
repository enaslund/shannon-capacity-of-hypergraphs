module

public import Mathlib

@[expose] public section

/-!
# Sparse linear expressions for product certificates

The variables at keys 0 through 6 are the constant one, target,
ordinary, marked, arm and two positive log shifts, in that order.
The profile at p / 10^12 uses keys 2p+10 and 2p+11.
-/

namespace Shannon.Ledger

abbrev Expr := List (ℕ × ℚ)

noncomputable def value (φ : ℕ → ℝ) (e : Expr) : ℝ :=
  (e.map fun t ↦ (t.2:ℝ) * φ t.1).sum

noncomputable def total (φ : ℕ → ℝ) (es : List Expr) : ℝ :=
  (es.map (value φ)).sum

noncomputable def prices (h x : ℝ → ℝ) (T U M Z plus minus : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => T
  | 2 => U
  | 3 => M
  | 4 => Z
  | 5 => plus
  | 6 => minus
  | k =>
    let p : ℝ := (((k-10)/2 : ℕ) : ℝ) / 10^12
    if k % 2 = 0 then h p else x p

end Shannon.Ledger
