import Cycle
import Progression
import Rigidity
import Cover
import Exceptions
import Tables
import Remainders
import Small
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Result

#print Cycles.Vertex
#print Cycles.Adj
#print Cycles.arc
#print Cycles.Walk
#print Cycles.Extended
#print Cycles.Optimal
#print Cycles.conjecture
#print Cycles.Row
#print Cycles.verified
#check Cycles.main
#check Cycles.solution
#check Cycles.lower
#check Cycles.shortest
#check Cycles.shortest_le
#check Cycles.all_radii
#check Cycles.unique_cover
#check Cycles.sound
#check Cycles.classification
#print axioms Cycles.shortest_le
#print axioms Cycles.shortest
#print axioms Cycles.vertices_iff
#print axioms Cycles.permutes
#print axioms Cycles.hits
#print axioms Cycles.count
#print axioms Cycles.lower
#print axioms Cycles.A.add_val
#print axioms Cycles.A.sub_val
#print axioms Cycles.A.lt
#print axioms Cycles.AP.interval
#print axioms Cycles.AP.within
#print axioms Cycles.AP.unique
#print axioms Cycles.AP.different
#print axioms Cycles.AP.ne
#print axioms Cycles.atoms_bounds
#print axioms Cycles.atoms_unique
#print axioms Cycles.atoms_total
#print axioms Cycles.exact_cover
#print axioms Cycles.wrap_eq
#print axioms Cycles.Row.center
#print axioms Cycles.Row.label
#print axioms Cycles.Row.side_arc
#print axioms Cycles.Row.side_hits
#print axioms Cycles.centers
#print axioms Cycles.labels
#print axioms Cycles.verified_cover
#print axioms Cycles.sound
#print axioms Cycles.checked0
#print axioms Cycles.checked1
#print axioms Cycles.checked2
#print axioms Cycles.checked3
#print axioms Cycles.checked4
#print axioms Cycles.checked5
#print axioms Cycles.case3
#print axioms Cycles.case4
#print axioms Cycles.case5
#print axioms Cycles.case6
#print axioms Cycles.case7
#print axioms Cycles.case8
#print axioms Cycles.case9
#print axioms Cycles.case10
#print axioms Cycles.case11
#print axioms Cycles.case12
#print axioms Cycles.case13
#print axioms Cycles.case14
#print axioms Cycles.case15
#print axioms Cycles.case16
#print axioms Cycles.case17
#print axioms Cycles.case18
#print axioms Cycles.case19
#print axioms Cycles.case20
#print axioms Cycles.case21
#print axioms Cycles.case22
#print axioms Cycles.case23
#print axioms Cycles.trim_iff
#print axioms Cycles.useful
#print axioms Cycles.all_radii
#print axioms Cycles.contact
#print axioms Cycles.capacity
#print axioms Cycles.exact_hits
#print axioms Cycles.unique_cover
#print axioms Cycles.center_for
#print axioms Cycles.no_overlap
#print axioms Cycles.exceptions
#print axioms Cycles.solution
#print axioms Cycles.main
#print axioms Cycles.classification

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Cycle", "Progression", "Rigidity", "Cover", "Exceptions", "Tables", "Remainders", "Small", "Result"]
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
