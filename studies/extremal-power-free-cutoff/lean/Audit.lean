import Threshold
import Insert
import Marks
import Agree
import Candidates
import Charge
import Counting
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Powers
#print Powers.Cut
#print Powers.AtLeast
#print Powers.Reject
#print Powers.Period
#print Powers.Violation
#print Powers.Bad
#print Powers.Free
#print Powers.Extremal
#print Powers.Upper
#print Powers.Conjecture5
#print Powers.Conjecture26
#print Powers.Insertion
#print Powers.Room
#print Powers.extensions
#print Powers.failed
#print Powers.good
#check Powers.continuation
#check Powers.Aligned.unique
#check Powers.charges
#check Powers.good_spec
#check Powers.failed_bound
#check Powers.good_bound
#check Powers.many_extensions
#check Powers.no_extremal
#check Powers.cutoff
#check Powers.prove26
#check Powers.prove5
#print axioms Powers.Violation.long
#print axioms Powers.Period.copy
#print axioms Powers.Violation.copy
#print axioms Powers.Period.reflect
#print axioms Powers.Violation.reflect
#print axioms Powers.Free.reflect
#print axioms Powers.Insertion.size
#print axioms Powers.Insertion.left
#print axioms Powers.Insertion.right
#print axioms Powers.Insertion.reflect
#print axioms Powers.Insertion.crosses
#print axioms Powers.insertAt_spec
#print axioms Powers.insertAt_at
#print axioms Powers.Extremal.blocked
#print axioms Powers.scale
#print axioms Powers.odd_scale
#print axioms Powers.Mark.unique
#print axioms Powers.mark_exists
#print axioms Powers.opposite
#print axioms Powers.continuation
#print axioms Powers.finish
#print axioms Powers.Aligned.unique
#print axioms Powers.Charge.unique
#print axioms Powers.shifted
#print axioms Powers.assign
#print axioms Powers.charges
#print axioms Powers.extensions_spec
#print axioms Powers.different
#print axioms Powers.ordered
#print axioms Powers.canonical_injective
#print axioms Powers.extension_count
#print axioms Powers.good_spec
#print axioms Powers.partition
#print axioms Powers.failed_bound
#print axioms Powers.good_bound
#print axioms Powers.many_extensions
#print axioms Powers.no_extremal
#print axioms Powers.cutoff
#print axioms Powers.prove26
#print axioms Powers.prove5

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Threshold", "Insert", "Marks", "Agree", "Candidates", "Charge", "Counting", "Powers"]
  let env ← getEnv
  let mut visited := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.toString ∈ mods then
      visited := visited+1
      let names := env.header.moduleData[idx]!.constNames
      let mut thms := 0
      let mut priv := 0
      let mut axioms : NameSet := {}
      for n in names do
        let some c := env.find? n | throwError "missing declaration {n}"
        if c.isTheorem then
          thms := thms + 1
          if isPrivateName n then priv := priv + 1
        for ax in (← collectAxioms n) do
          unless ax == ``Classical.choice || ax == ``propext || ax == ``Quot.sound do
            throwError "unexpected dependency {ax} in {n}"
          axioms := axioms.insert ax
      IO.println s!"CHECK {mod} {names.size} {thms} {priv} {axioms.toList}"
  unless visited == mods.length do throwError "did not visit every module"
