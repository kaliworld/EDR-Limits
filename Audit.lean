module

import EDR
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
Run with `lake env lean -DwarningAsError=true Audit.lean` after `lake build`.
Inspect the transitive dependencies, including imported library proofs.
-/

open Lean

set_option warningAsError true

#print axioms EDR.halting_zero_diagonal
#print axioms EDR.total_reduction
#print axioms EDR.virus_complete
#print axioms EDR.no_perfect_release
#print axioms EDR.unbounded_release_errors
#print axioms EDR.unbounded_gap_errors
#print axioms EDR.detector_error
#print axioms EDR.unbounded_errors
#print axioms EDR.committed_iff
#print axioms EDR.fixed_input_undecidable

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  -- With the module system, imported theorem bodies can be hidden.
  -- Check *every* public declaration, without filtering on isTheorem.
  for (name, _) in (← getEnv).constants do
    if (`EDR).isPrefixOf name then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
  if checked == 0 then throwError "No EDR declarations found"
  logInfo m!"Checked {checked} declarations in namespace EDR."
