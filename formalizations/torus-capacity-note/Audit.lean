module

import TorusNote
import Lean.Util.CollectAxioms

/-!
Run after building with `lake env lean Audit.lean`. Fail if any of the
main results or the auxiliary geometric statements use extra axioms.
-/

#check TorusNote.main_results
#print axioms TorusNote.main_results

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[``TorusNote.main_results, ``TorusNote.completed_rates,
    ``TorusNote.energy_identity, ``TorusNote.energy_bound, ``TorusNote.energy_range,
    ``TorusNote.layer, ``TorusNote.padded_layer, ``TorusNote.odd_fibre,
    ``TorusNote.half_interval, ``TorusNote.even_of_improvement,
    ``TorusNote.coefficient_improves, ``TorusNote.field_growth,
    ``TorusNote.equivalence, ``TorusNote.admissible_iff_le, ``TorusNote.single_example,
    ``TorusNote.finite_field_bound, ``TorusNote.finite_integer_bound,
    ``TorusNote.finite_field_limits, ``TorusNote.Jinf_digits,
    ``TorusNote.behrend_eventually, ``TorusNote.integer_limsup]
  for result in results do
    let extra := (← collectAxioms result).filter (fun ax => !allowed.contains ax)
    unless extra.isEmpty do
      throwError m!"{result} has unexpected axioms {extra}"
  logInfo m!"Axiom check passed for {results.size} declarations."
