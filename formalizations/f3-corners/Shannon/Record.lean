module

public import Shannon.Verify0
public import Shannon.Verify1
public import Shannon.Verify2

/-!
# The ternary corners bound

Combine the three certified groups. The last calculation adds their
sixty row bounds. The cost, rounding and quadrature inequalities
are applied by `Scheme.capacity_lower`.
-/

public section
namespace Shannon.TernaryCorner
open Data Quad Finset

/-- The lower bound obtained by matching triples of positions. -/
theorem record : 7.7945850428046 < capacity corner := by
  let g : J → Scheme := ![Group0.scheme, Group1.scheme, Group2.scheme]
  let v : J → Node → ℕ := ![Group0.lower, Group1.lower, Group2.lower]
  have h : ∀ i, (g i).Certified i (v i) := by
    intro i
    fin_cases i
    · exact Group0.certified
    · exact Group1.certified
    · exact Group2.certified
  refine lt_of_lt_of_le ?_ (Scheme.capacity_lower h)
  have total : (∑ i, ∑ x, v i x) = 7779003671934 := by decide +kernel
  rw [total]
  norm_num [Scheme.allowance, δ, tol]

end Shannon.TernaryCorner
