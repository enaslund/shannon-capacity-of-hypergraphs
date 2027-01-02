module

public import F7AP.Spectrum

public section
namespace Shannon
open Filter Topology

/-- The strict lower bound for the four-term progression relation on 𝔽₇. -/
theorem f7_4ap_record :
    5.158206247714531362619060397353 < capacity4 P74 :=
  Seven.record

/-- The ordinary limit of the nth roots of the maximum set sizes equals capacity. -/
theorem f7_4ap_growth :
    Tendsto (fun n : ℕ => (r74 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity4 P74)) :=
  Seven.rate_limit

/-- Every sufficiently large dimension admits a set larger than the stated power. -/
theorem large_f7_4ap_free :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod 7), FourAPFree s ∧
      (5.158206247714531362619060397353 : ℝ)^n < s.ncard := by
  filter_upwards [eventually_gt_atTop 0, f7_4ap_growth.eventually (lt_mem_nhds f7_4ap_record)]
    with n hn h
  obtain ⟨s, hs, he⟩ := Seven.attained n
  refine ⟨s, hs, ?_⟩
  have t := pow_lt_pow_left₀ h (by norm_num) hn.ne'
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn.ne', he] at t

/-- A 26-point alphabet in the plane gives this bound on its own. -/
theorem f7_4ap_plane : Real.sqrt 26 ≤ capacity4 P74 :=
  Seven.plane_bound

/-- Fix both the initial and the final state of a path through h periods. -/
theorem f7_4ap_powers (h : ℕ) (i j : Fin 2) :
    (f7Period (capacity4 P74) ^ h) i j ≤ capacity4 P74 ^ (238 * h) :=
  (Seven.powers h i j).2

/-- At the true capacity the cost is above both diagonal entries,
and the determinant of zI minus the period matrix is nonnegative. -/
theorem f7_4ap_determinant :
    let x := capacity4 P74
    let M := f7Period x
    let z := x^238
    M 0 0 < z ∧ M 1 1 < z ∧ M 0 1 * M 1 0 ≤ (z - M 0 0) * (z - M 1 1) :=
  Seven.determinant

/-- The explicit root formula equals the spectral radius over ℂ. -/
theorem f7_4ap_radius (x : ℝ) (hx : 0 < x) :
    spectralRadius ℂ ((f7Period x).map Complex.ofReal) =
      ENNReal.ofReal (radius2 (f7Period x)) :=
  Seven.spectral (Seven.period_pos hx)

/-- The spectral radius at capacity is bounded by the cost of 238 coordinates. -/
theorem f7_4ap_matrix :
    spectralRadius ℂ ((f7Period (capacity4 P74)).map Complex.ofReal) ≤
      ENNReal.ofReal (capacity4 P74 ^ 238) := by
  rw [f7_4ap_radius _ Seven.pos]
  exact ENNReal.ofReal_le_ofReal Seven.matrix_bound

/-- At the target rational the determinant has the opposite sign. -/
theorem f7_4ap_test :
    let q : ℝ := 5.158206247714531362619060397353
    let M := f7Period q
    let z := q^238
    M 0 0 < z ∧ M 1 1 < z ∧ (z - M 0 0) * (z - M 1 1) < M 0 1 * M 1 0 :=
  Seven.numerical

/-- The unique positive solution of the spectral equation lies strictly
above the rational target and is itself a lower bound on capacity. -/
theorem f7_4ap_exact :
    ∃ r : ℝ, 0 < r ∧ r^238 = radius2 (f7Period r) ∧
      (∀ x : ℝ, 0 < x → x^238 = radius2 (f7Period x) → x = r) ∧
      5.158206247714531362619060397353 < r ∧ r ≤ capacity4 P74 :=
  Seven.exact_bound

end Shannon
