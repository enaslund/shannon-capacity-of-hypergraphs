module

public import Petals.Three
public import Petals.Families
public import Petals.Limits
public import Petals.Four
public import Petals.Five
public import Shannon.AdmCertificate

/-! # Lower bounds for binary k-sunflowers and fractional capacity -/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- The three-petal case agrees with the binary triple capacity. -/
theorem sf_three : thetaSF 3 = capacity S2 :=
  Petals.three

/-- The growth rate of families forbidding k distinct sets with equal pairwise intersections. -/
theorem sf_growth {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (sfNumber k n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (thetaSF k)) :=
  Petals.growth hk

/-- Fractional exclusion implies ordinary exclusion at unit prices. -/
theorem sf_fractional_le (k : ℕ) : fracSF k 1 1 ≤ thetaSF k :=
  Petals.frac_le_theta k

/-- The weighted fractional upper bound holds already at every finite length. -/
theorem sf_fractional_weight {k n : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {A : Finset (Word n)} (h : FractionalCode k A) :
    binaryWeight u v A ≤ max u (u + v - u/k) ^ n :=
  Petals.weight_bound hk h hu hv

/-- Weighted fractional capacity, including zero prices. -/
theorem sf_fractional_upper {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    fracSF k u v ≤ max u (u + v - u/k) :=
  Petals.frac_upper hk hu hv

/-- The prefix-weight bound valid for every positive k. -/
theorem sf_geometric {k : ℕ} (hk : 1 ≤ k) : 2 - 2/(k:ℝ) ≤ fracSF k 1 1 :=
  Petals.Block.geometric_lower hk

/-- The block estimate holds even under fractional exclusion. -/
theorem sf_fractional_lower {k : ℕ} (hk : 1 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ fracSF k 1 1 :=
  Petals.Block.fractional_lower hk

/-- An absolute error constant for ordinary binary k-sunflowers. -/
theorem sf_lower {k : ℕ} (hk : 1 ≤ k) :
    2 - 1/(k:ℝ) - 1000/(k:ℝ)^(3/2:ℝ) ≤ thetaSF k :=
  (sf_fractional_lower hk).trans (sf_fractional_le k)

/-- The leading coefficient for fractional codes is exactly one. -/
theorem sf_fractional_limit :
    Tendsto (fun k : ℕ => (k:ℝ) * (2 - fracSF k 1 1)) atTop (𝓝 1) :=
  Petals.frac_limit

/-- The ordinary capacity has deficit coefficient at most one. -/
theorem sf_limsup :
    limsup (fun k : ℕ => (k:ℝ) * (2 - thetaSF k)) atTop ≤ 1 :=
  Petals.ordinary_limsup

/-- The signed ten-site construction with four-position marks. -/
theorem sf4_marked : 1.65372 < thetaSF 4 :=
  Petals.Four.lower Adm.Partition.record

/-- The four-petal target. -/
theorem sf4_lower : 1.653683187194 < thetaSF 4 :=
  lt_trans (by norm_num) sf4_marked

/-- The two-phase 45-site construction. -/
theorem sf5_periodic : 1.72643 < thetaSF 5 :=
  Petals.Five.lower

/-- The five-petal target. -/
theorem sf5_lower : 1.726421969008 < thetaSF 5 :=
  lt_trans (by norm_num) sf5_periodic

end Shannon
