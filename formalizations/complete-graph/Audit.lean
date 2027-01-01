module

import CompleteGraph
import all Lean.Util.CollectAxioms

/-!
# Dependency audit

Run with `lake env lean Audit.lean` to list the dependencies of the main
results and check every local declaration for extra axioms. The optional
`scripts/check_proofs.sh` also exports these declarations and all their
proof dependencies and replays them through the Lean kernel.
-/

-- Definitions and finite constructions
#print axioms Shannon.Complete.k_one
#print axioms Shannon.Complete.k_two
#print axioms Shannon.Complete.k_three
#print axioms Shannon.Complete.K_three
#print axioms Shannon.Complete.Ternary.bound
#print axioms Shannon.Complete.ternary_cube
#print axioms Shannon.Complete.ternary_exact
#print axioms Shannon.Complete.upper_three
#print axioms Shannon.Complete.F_eq_mass
#print axioms Shannon.Complete.kWeighted_eq_mass
#print axioms Shannon.Complete.F_one
#print axioms Shannon.Complete.F_step
#print axioms Shannon.Complete.units
#print axioms Shannon.Complete.family_code
#print axioms Shannon.Complete.family_bound_ordered
#print axioms Shannon.Complete.family_bound
#print axioms Shannon.Complete.binary_step
#print axioms Shannon.Complete.binary_six_step
#print axioms Shannon.Complete.geometric
#print axioms Shannon.Complete.sunflower_of_four
#print axioms Shannon.Complete.binary_strict_step
#print axioms Shannon.Complete.binary_return_refined

-- The optimal sunflower base and finite separation
#print axioms Shannon.Complete.k_le_c₃
#print axioms Shannon.Complete.k_lt_c₃
#print axioms Shannon.Complete.c₃_le_iff
#print axioms Shannon.Complete.c₃_eq
#print axioms Shannon.Complete.c₃_eq_ordered
#print axioms Shannon.Complete.c₃_eq_fixed
#print axioms Shannon.Complete.tendsto_k
#print axioms Shannon.Complete.tendsto_o
#print axioms Shannon.Complete.tendsto_k_real
#print axioms Shannon.Complete.uniform_iff
#print axioms Shannon.Complete.ordered_uniform_iff
#print axioms Shannon.Complete.fixed_iff_c₃_le
#print axioms Shannon.Complete.least_fixed
#print axioms Shannon.Complete.binary_threshold
#print axioms Shannon.Complete.binary_gain
#print axioms Shannon.Complete.o_le_k
#print axioms Shannon.Complete.ordered_step
#print axioms Shannon.Complete.o_strict_step
#print axioms Shannon.Complete.gap
#print axioms Shannon.Complete.gap_extended
#print axioms Shannon.Complete.gap_of_bound
#print axioms Shannon.Complete.k_strict
#print axioms Shannon.Complete.sqrt_ten_le_c₃

-- Upper bounds
#print axioms Shannon.Complete.weighted_perm
#print axioms Shannon.Complete.weighted_sorted
#print axioms Shannon.Complete.square_root
#print axioms Shannon.Complete.square_root_weighted
#print axioms Shannon.Complete.cube_root
#print axioms Shannon.Complete.cube_upper
#print axioms Shannon.Complete.cube_root_cuts
#print axioms Shannon.Complete.cube_root_weighted
#print axioms Shannon.Complete.cube_construction
#print axioms Shannon.Complete.cube_eventually
#print axioms Shannon.Complete.finite_upper

-- The four- and five-letter constructions
#print axioms Shannon.Complete.Thirteen.return_bound
#print axioms Shannon.Complete.F_secant
#print axioms Shannon.Complete.four_closed
#print axioms Shannon.Complete.four_of_binary
#print axioms Shannon.Complete.four_of_mass
#print axioms Shannon.Complete.binary_return
#print axioms Shannon.Complete.solstice
#print axioms Shannon.Complete.four_unit
#print axioms Shannon.Complete.five_unit
#print axioms Shannon.Complete.Tilt.verified
#print axioms Shannon.Complete.tilted_unit
#print axioms Shannon.Complete.weighted_twenty_one_twentieths
#print axioms Shannon.Complete.weighted_return
#print axioms Shannon.Complete.four
#print axioms Shannon.Complete.four_refined
#print axioms Shannon.Complete.five_refined
#print axioms Shannon.Complete.feedback_input_refined
#print axioms Shannon.Complete.feedback_return_refined
#print axioms Shannon.Complete.five

-- Uniform lower estimates and the numerical table
#print axioms Shannon.Complete.six_step
#print axioms Shannon.Complete.k_step
#print axioms Shannon.Complete.Growth.envelope
#print axioms Shannon.Complete.lower_general
#print axioms Shannon.Complete.lower_ordered
#print axioms Shannon.Complete.lower_ordered_shifted
#print axioms Shannon.Complete.lower_shifted
#print axioms Shannon.Complete.lower_9618
#print axioms Shannon.Complete.lower_continue
#print axioms Shannon.Complete.lower_table
#print axioms Shannon.Complete.twenty
#print axioms Shannon.Complete.above_three
#print axioms Shannon.Complete.five_twelve
#print axioms Shannon.Complete.lower_tail
#print axioms Shannon.Complete.two_sided

-- Every sufficiently large length
#print axioms Shannon.Complete.large_codes
#print axioms Shannon.Complete.four_codes
#print axioms Shannon.Complete.five_codes
#print axioms Shannon.Complete.more_than_ternary

-- Scales of the gaps and the effect of ordering the weights
#print axioms Shannon.Complete.gap_dichotomy
#print axioms Shannon.Complete.eventually_above_sqrt_ten
#print axioms Shannon.Complete.oWeighted_one
#print axioms Shannon.Complete.ordered_comparison
#print axioms Shannon.Complete.ordered_mass
#print axioms Shannon.Complete.square_root_mass
#print axioms Shannon.Complete.cube_root_mass

-- Matrix bounds
#print axioms Shannon.Complete.arm_prices
#print axioms Shannon.Complete.clifford
#print axioms Shannon.Complete.upper_four
#print axioms Shannon.Complete.upper_five
#print axioms Shannon.Complete.upper_six
#print axioms Shannon.Complete.upper_seven
#print axioms Shannon.Complete.upper_eight
#print axioms Shannon.Complete.upper_nine

-- The first steps and the unrestricted continuation bound
#print axioms Shannon.Complete.projective
#print axioms Shannon.Complete.Growth.step_all
#print axioms Shannon.Complete.lower_restart

-- The extremal function for fixed uniformity
#print axioms Shannon.Complete.Uniform.factorial_bound
#print axioms Shannon.Complete.M₃_attained
#print axioms Shannon.Complete.M₃_greatest
#print axioms Shannon.Complete.le_M₃
#print axioms Shannon.Complete.c₃_eq_uniform
#print axioms Shannon.Complete.eventually_M₃
#print axioms Shannon.Complete.tendsto_M₃
#print axioms Shannon.Complete.limits

-- Real limits in the presence of a uniform upper bound
#print axioms Shannon.Complete.real_limits
#print axioms Shannon.Complete.SunflowerBound.of_nat
#print axioms Shannon.Complete.sunflower_iff_capacities
#print axioms Shannon.Complete.real_supremum

-- Numerical endpoints and the interval table
#print axioms Shannon.Complete.cube_refined
#print axioms Shannon.Complete.cube_rounded
#print axioms Shannon.Complete.upper_10
#print axioms Shannon.Complete.upper_11
#print axioms Shannon.Complete.upper_12
#print axioms Shannon.Complete.upper_13
#print axioms Shannon.Complete.upper_14
#print axioms Shannon.Complete.upper_15
#print axioms Shannon.Complete.upper_16
#print axioms Shannon.Complete.upper_17
#print axioms Shannon.Complete.upper_18
#print axioms Shannon.Complete.upper_19
#print axioms Shannon.Complete.upper_20
#print axioms Shannon.Complete.upper_21
#print axioms Shannon.Complete.upper_22
#print axioms Shannon.Complete.upper_23
#print axioms Shannon.Complete.upper_24
#print axioms Shannon.Complete.upper_25
#print axioms Shannon.Complete.upper_table
#print axioms Shannon.Complete.interval_table
#print axioms Shannon.Complete.four_interval
#print axioms Shannon.Complete.five_interval

-- Piecewise interpolation and the improved lower bounds
#print axioms Shannon.Complete.Growth.Curve.rate
#print axioms Shannon.Complete.Growth.Curve.period
#print axioms Shannon.Complete.lower_curve_ordered
#print axioms Shannon.Complete.lower_ordered_two
#print axioms Shannon.Complete.lower_ordered_nine
#print axioms Shannon.Complete.lower_curve
#print axioms Shannon.Complete.lower_from_four
#print axioms Shannon.Complete.lower_from_seven
#print axioms Shannon.Complete.lower_from_eight
#print axioms Shannon.Complete.bounds

-- Finite extremal functions and simultaneous limits
#print axioms Shannon.Complete.independent_iff
#print axioms Shannon.Complete.alpha_attained
#print axioms Shannon.Complete.alpha_greatest
#print axioms Shannon.Complete.alpha_mono
#print axioms Shannon.Complete.alpha_stable
#print axioms Shannon.Complete.alpha_le_M₃
#print axioms Shannon.Complete.alpha_limit
#print axioms Shannon.Complete.k_eq_sup_alpha
#print axioms Shannon.Complete.alpha_binary
#print axioms Shannon.Complete.binary_le_alpha
#print axioms Shannon.Complete.alpha_one
#print axioms Shannon.Complete.Grid.card_le
#print axioms Shannon.Complete.alpha_two
#print axioms Shannon.Complete.joint_limit
#print axioms Shannon.Complete.growing_limit
#print axioms Shannon.Complete.diagonal_limit
#print axioms Shannon.Complete.maximum_limit
#print axioms Shannon.Complete.alpha_lower
#print axioms Shannon.Complete.alpha_upper
#print axioms Shannon.Complete.alpha_bounds
#print axioms Shannon.Complete.alpha_upper_table
#print axioms Shannon.Complete.alpha_intervals
#print axioms Shannon.Complete.alpha_above_three

-- Finite unequal-price bounds and their affine consequences
#print axioms Shannon.Complete.cube_log
#print axioms Shannon.Complete.cube_middle
#print axioms Shannon.Complete.cube_cutoff
#print axioms Shannon.Complete.cube_eventually_of_lt
#print axioms Shannon.Complete.cube_transition
#print axioms Shannon.Complete.cube_intermediate
#print axioms Shannon.Complete.cube_42
#print axioms Shannon.Complete.cube_4199
#print axioms Shannon.Complete.cube_41985
#print axioms Shannon.Complete.cube_uniform
#print axioms Shannon.Complete.Trial.Table.Explicit.best_lt

-- Convexity at a second weight and the signed comparison
#print axioms Shannon.Complete.four_tilt
#print axioms Shannon.Complete.five_tilt
#print axioms Shannon.Complete.Feedback.extrapolate
#print axioms Shannon.Complete.Feedback.cut
#print axioms Shannon.Complete.Feedback.improve
#print axioms Shannon.Complete.Profiles.opposite
#print axioms Shannon.Complete.feedback_input
#print axioms Shannon.Complete.feedback_return
#print axioms Shannon.Complete.binary_five
#print axioms Shannon.Complete.Profiles.Split.sound
#print axioms Shannon.Complete.Profiles.signs

-- The discrete gain in the general lower bound
#print axioms Shannon.Complete.Growth.Piece.increment
#print axioms Shannon.Complete.Growth.Curve.rate_log
#print axioms Shannon.Complete.Growth.Curve.period_tail
#print axioms Shannon.Complete.lower_all_log
#print axioms Shannon.Complete.lower_log
#print axioms Shannon.Complete.lower_log_ordered
#print axioms Shannon.Complete.lower_log_tail

-- Combined estimates and their finite-length versions
#print axioms Shannon.Complete.cube_uniform_root
#print axioms Shannon.Complete.bounds_refined
#print axioms Shannon.Complete.alpha_of_cube
#print axioms Shannon.Complete.alpha_uniform
#print axioms Shannon.Complete.alpha_log
#print axioms Shannon.Complete.alpha_refined
#print axioms Shannon.Complete.lower_envelope_tendsto
#print axioms Shannon.Complete.k_isBigO

-- Strict endpoints at scale 10¹⁵
#print axioms Shannon.Complete.precise_lower
#print axioms Shannon.Complete.precise_interval
#print axioms Shannon.Complete.precise_improves
#print axioms Shannon.Complete.alpha_precise_intervals
#print axioms Shannon.Complete.interval_4
#print axioms Shannon.Complete.interval_5
#print axioms Shannon.Complete.interval_6
#print axioms Shannon.Complete.interval_7
#print axioms Shannon.Complete.interval_8
#print axioms Shannon.Complete.interval_9
#print axioms Shannon.Complete.interval_10
#print axioms Shannon.Complete.interval_11
#print axioms Shannon.Complete.interval_12
#print axioms Shannon.Complete.interval_13
#print axioms Shannon.Complete.interval_14
#print axioms Shannon.Complete.interval_15
#print axioms Shannon.Complete.interval_16
#print axioms Shannon.Complete.interval_17
#print axioms Shannon.Complete.interval_18
#print axioms Shannon.Complete.interval_19
#print axioms Shannon.Complete.interval_20
#print axioms Shannon.Complete.interval_21
#print axioms Shannon.Complete.interval_22
#print axioms Shannon.Complete.interval_23
#print axioms Shannon.Complete.interval_24
#print axioms Shannon.Complete.interval_25
#print axioms Shannon.Complete.interval_26
#print axioms Shannon.Complete.interval_30
#print axioms Shannon.Complete.interval_32
#print axioms Shannon.Complete.interval_40
#print axioms Shannon.Complete.interval_48
#print axioms Shannon.Complete.interval_50
#print axioms Shannon.Complete.interval_64
#print axioms Shannon.Complete.interval_100
#print axioms Shannon.Complete.interval_128
#print axioms Shannon.Complete.interval_256
#print axioms Shannon.Complete.interval_512

-- Reject any unexpected axiom in the transitive dependencies of a
-- declaration of this project, even outside the list printed above.
open Lean in
set_option maxHeartbeats 20000000 in
run_cmd do
  -- Include private declarations and proof bodies from every project module.
  let env ← importModules #[{ module := `CompleteGraph }] {} (level := .private)
  let mut modules : Nat := 0
  let mut decls : Array (Name × ConstantInfo) := #[]
  for m in env.header.modules, data in env.header.moduleData do
    if (`CompleteGraph).isPrefixOf m.module then
      modules := modules + 1
      decls := decls ++ data.constants.map (m.module, ·)
  -- Share Lean's dependency cache across all declarations in this environment.
  let axioms := CollectAxioms.runM env do
    decls.mapM fun (_, c) => CollectAxioms.collectAndGet (fun _ _ => none) c.name
  for (m, c) in decls, axs in axioms do
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {c.name} from {m}"
  let theorems := decls.countP (·.2.isTheorem)
  if theorems == 0 then throwError "No CompleteGraph theorems found"
  logInfo m!"Axiom check passed for {decls.size} declarations including {theorems} theorems in {modules} modules"
