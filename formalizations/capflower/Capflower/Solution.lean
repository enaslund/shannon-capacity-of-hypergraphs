module

public import Capflower.Bounds
public import Capflower.Cycle
public import Capflower.Finite
public import Capflower.Joint
public import Capflower.Lower
public import Capflower.Quartic
public import Capflower.Shear
public import Capflower.Sixth
public import Capflower.Square
public import Capflower.Upper

/-!
# Capflower inequalities

* `Shannon.capflower_of_capset` transfers any positive lower bound.
* `Shannon.capflower_rational` and `Shannon.capflower_power` give its two branches.
* `Shannon.capflower_lower` and `Shannon.capflower_lower_refined` give decimal corollaries.
* `Shannon.capflower_unconditional` follows from the rational and parabolic bounds.
* `Shannon.capflower_square` strengthens the reflected-line bound by a fixed factor.
* The cubic, quartic and sixth-power bounds retain the sunflower and signed capacities.
* `Shannon.capflower_weighted_cubic` and `Shannon.capflower_weighted_quartic` use letter weights.
* `Shannon.capflower_joint_cubic` retains the capacity of the capset and sunflower product.
* `Shannon.capflower_parabola` and `Shannon.capflower_upper` are the two upper bounds.
* `Shannon.capflower_cycle_product` interpolates the two sides of the parabolic bound.
* `Shannon.capflower_finite` gives a uniform factor below one at every finite length.
-/

@[expose] public section

namespace Shannon
local notation "Θ" => capacity

/-- Below the given threshold the cyclic triangle and the capset graph
have strictly supermultiplicative capacity. -/
theorem capflower_activation (h : 464 * Θ C3 ^ 3 ≤ 6885) :
    Θ C3 * Θ Cyclic3 < 3 * Θ CF ∧
    Θ C3 * Θ Cyclic3 <
      Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) := by
  have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hc := zero_lt_one.trans_le (one_le_capacity CF_diag)
  have e : 2 * Θ C3 < 3 * Θ CF := by
    by_contra! he
    linarith only [capflower_power, mul_le_mul_of_nonneg_left h hg.le,
      pow_le_pow_left₀ (by positivity) he 4]
  have t := (mul_le_mul_of_nonneg_left cyclic3_le_two hg.le).trans_lt
    ((mul_comm _ _).le.trans_lt e)
  exact ⟨t, t.trans_le capflower_cycle_product.1⟩

end Shannon
