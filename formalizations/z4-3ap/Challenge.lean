module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Three distinct terms in arithmetic progression modulo four

How many points of (ℤ/4ℤ)ⁿ can we choose without taking three distinct
points x, y, z with x + z = 2y? The maximum size grows at a rate strictly
greater than 3.027886516939529631716935613535. The decimal is exact.

The equation alone allows a midpoint to differ from two equal endpoints.
For instance, (0, 2, 0) is allowed since 0 + 0 = 2 + 2 modulo four.
When the endpoints differ, cancellation forces the three terms to be
pairwise distinct.
-/

@[expose] public section
namespace Z4ThreeTerm
open Filter Topology

/-- In a progression with distinct endpoints, the midpoint differs from both.
Equal endpoints are allowed, even when the midpoint differs from them. -/
def Free {n : ℕ} (s : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + z = y + y → x = z

/-- Maximum size of a set in dimension n with no three distinct terms in progression. -/
noncomputable def r (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = k}

/-- The supremum of the rates in positive dimensions. -/
noncomputable def T : ℝ :=
  sSup {t | ∃ n : ℕ, 0 < n ∧ t = (r n : ℝ) ^ (n⁻¹ : ℝ)}

/-- The n-th roots of the maximum sizes converge to T. -/
theorem rate_tendsto :
    Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 T) := sorry

/-- Four simultaneous quotient recursions give this strict lower bound. -/
theorem quotient_bound : 3.027886516939529631716935613535 < T := sorry

/-- Every sufficiently large dimension admits a set exceeding this bound. -/
theorem large_sets :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ZMod 4),
      Free s ∧ (3.027886516939529631716935613535 : ℝ) ^ n < s.card := sorry

/-- Each block of eight coordinates contributes a factor of 6980, up to a
linear loss in the number of blocks. Any remaining coordinates may be fixed. -/
theorem eight_blocks (m n : ℕ) (h : 8 * m ≤ n) : 6980 ^ m ≤ (118 * m + 1) * r n := sorry

/-- The rate obtained from the eight-coordinate construction. -/
theorem ordered_bound :
    3.02330475 < (6980 : ℝ) ^ (1 / 8 : ℝ) ∧ (6980 : ℝ) ^ (1 / 8 : ℝ) ≤ T := sorry

/-- A single rank sum gives more than 1.23 times 82^384 points in dimension 1536. -/
theorem finite_bound : 123 * 82 ^ 384 < 100 * r 1536 := sorry

end Z4ThreeTerm
