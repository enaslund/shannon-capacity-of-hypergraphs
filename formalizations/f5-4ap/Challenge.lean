module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

/-!
# Four-term arithmetic progressions over the five-element field

We exclude x, x + d, x + 2d, x + 3d for d ≠ 0. These are vector equations,
with the same term playing each role in every coordinate. We ask for the
asymptotic growth rate, a strict improvement on the six-dimensional
benchmark, and a separate proof of that benchmark. All decimals are exact.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- In a four-term progression contained in the set, the step must vanish. -/
def FourAPFree {n : ℕ} (s : Set (Fin n → ZMod 5)) : Prop :=
  ∀ x d, x ∈ s → x + d ∈ s → x + 2 • d ∈ s → x + 3 • d ∈ s → d = 0

/-- The maximum cardinality of a four-term-progression-free subset of 𝔽₅ⁿ. -/
def r4 (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 5), FourAPFree s ∧ s.ncard = k}

/-- Θ(P₅,₄), the supremum of the positive-dimensional rates. -/
def theta54 : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ r = (r4 n : ℝ) ^ (n⁻¹ : ℝ)}

/-- The graph of the norm cubic plus the anisotropic binary quadratic form. -/
def normGraph : Set (Fin 6 → ZMod 5) :=
  {z | let a := z 0
       let b := z 1
       let c := z 2
       z 5 = a^3 - 2*a^2*c + a*b^2 + 3*a*b*c + a*c^2 - b^3 - b*c^2 + c^3
         + ((z 3)^2 - 2*(z 4)^2)}

/-- The strict lower bound for the Shannon capacity of four-term progressions. -/
theorem f5_4ap_record :
    3.8487917777767849051269231725 < theta54 := sorry

/-- The supremum is also the limit of the nth roots of the maxima. -/
theorem f5_4ap_growth :
    Tendsto (fun n : ℕ => (r4 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 theta54) := sorry

/-- Sets beating the stated exponential bound in every sufficiently large dimension. -/
theorem large_f5_4ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 5), FourAPFree s ∧
      (3.8487917777767849051269231725 : ℝ) ^ n < s.ncard := sorry

/-- The six-dimensional construction of Führer and Taranchuk. -/
theorem f5_4ap_norm_graph :
    FourAPFree normGraph ∧ normGraph.ncard = 3125 := sorry

/-- The product bound, including r₄(6) ≥ 3125. -/
theorem f5_4ap_norm_powers (m : ℕ) : 3125^m ≤ r4 (6*m) := sorry

/-- The norm graph alone gives the benchmark rate and its strict decimal lower bound. -/
theorem f5_4ap_norm_bound :
    3.82362245665865006928133242542674692994516935672594 < (5 : ℝ) ^ (5/6 : ℝ) ∧
    (5 : ℝ) ^ (5/6 : ℝ) ≤ theta54 := sorry

/-- The decimal in the new bound strictly improves the norm graph rate. -/
theorem f5_4ap_improvement :
    (5 : ℝ) ^ (5/6 : ℝ) < 3.8487917777767849051269231725 := sorry

end Shannon
