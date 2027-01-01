module

public import CompleteGraph.Solution

/-!
# Shannon capacity of complete 3-uniform hypergraphs

Import this module and open `Shannon.Complete`. The independent Palomar
statements are in `CompleteGraph.Challenge`.

* `independent_iff`, `alpha_greatest`, `k_eq_sup_alpha` and `alpha_limit`
  describe the rates using finite sets of words. See `alpha_binary`,
  `alpha_one` and `alpha_two` for exact finite values.
* `c₃_eq`, `c₃_eq_ordered`, `c₃_eq_fixed`, `limits` and `joint_limit`
  identify the optimal three-petal sunflower base. `real_limits` gives
  the real-valued version under any uniform exponential bound.
  `sunflower_iff_capacities` and `real_supremum` use finite families of
  finite sets on arbitrary ground types. See `family_code`, `gap_extended`
  and `k_strict` for the finite results.
* `K_three` identifies the cap-set relation and `ternary_exact` gives
  the algebraic upper bound. `four_refined` and `five_refined` use the
  two-weight input to the thirteen-word construction. `above_three`
  applies from twenty letters on.
* `precise_interval` proves both columns of `bounds.csv`, and
  `alpha_precise_intervals` transfers them to large finite lengths.
  `precise_improves` compares all 509 lower bounds to the earlier table.
  See `interval_4` through `interval_26` and `interval_512` for examples.
* `bounds_refined` combines the general estimates from four letters on.
  `lower_envelope_tendsto` and `k_isBigO` give the asymptotics.
  See `lower_curve`, `lower_restart`, `lower_log_tail` and `gap_dichotomy`
  for more lower bounds and the possible scales of the gap.
* `square_root`, `cube_root`, `cube_uniform`, `cube_log` and `clifford`
  give upper estimates. `square_root_mass`, `cube_root_mass` and
  `ordered_mass` give weighted versions and compare weight permutations.

See README.md for the formulas and Audit.lean for proof checks.
-/
