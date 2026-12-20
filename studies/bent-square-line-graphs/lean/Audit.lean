import Digraphs
import Source
import Turns
import Seed
import Attach
import Extend
import Strips
import Caps
import Witness
import CoreGraph
import Deletions
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Minimal

#print Squares.Graph
#print Squares.Directed
#print Squares.Directed.Edge
#print Squares.Directed.meet
#print Squares.Line
#print Squares.Induced
#print Squares.Forbidden
#print Squares.Model
#print Squares.four
#print Squares.bic
#print Squares.HasEdge
#print Squares.Apart
#print Squares.Joint
#print Squares.Seam
#print Squares.Pieces
#print Squares.Described
#print Squares.Separated
#print Squares.Conjecture
#print Squares.Restricted
#print Squares.Example.parts
#print Squares.Mark.step
#print Squares.strip
#print Squares.Straight
#print Squares.Example.index
#print Squares.Example.Valid
#check Squares.counterexample
#check Squares.restricted_false
#check Squares.Example.proper
#check Squares.Example.pieces
#check Squares.Example.size
#check Squares.Example.bipartite
#check Squares.Example.outside
#check Squares.Example.nonminimal
#check Squares.classification
#check Squares.strip_size
#check Squares.redundant
#check Squares.obstruction
#check Squares.bent
#check Squares.Example.core_size
#check Squares.Example.critical
#check Squares.Example.unique
#check Squares.Example.minimal
#print axioms Squares.Model.line
#print axioms Squares.Model.diff
#print axioms Squares.Line.model
#print axioms Squares.Line.pull
#print axioms Squares.Model.Turn.flip
#print axioms Squares.Model.Turn.busy
#print axioms Squares.Model.Turn.separate
#print axioms Squares.Model.turn
#print axioms Squares.Model.Turn.rotate
#print axioms Squares.Model.fork
#print axioms Squares.Model.Same.corner
#print axioms Squares.start_free
#print axioms Squares.start_active
#print axioms Squares.Mark.side
#print axioms Squares.Mark.turns
#print axioms Squares.Mark.active_step
#print axioms Squares.Mark.clean_old
#print axioms Squares.Mark.dirty_bend
#print axioms Squares.Mark.distinct
#print axioms Squares.Mark.oriented
#print axioms Squares.Mark.mixed
#print axioms Squares.Mark.fresh
#print axioms Squares.Mark.step_line
#print axioms Squares.Mark.straight
#print axioms Squares.strip_size
#print axioms Squares.strip_active
#print axioms Squares.strip_more
#print axioms Squares.strip_free
#print axioms Squares.classification
#print axioms Squares.redundant
#print axioms Squares.Model.Same.opposite
#print axioms Squares.Mark.proper
#print axioms Squares.Mark.tied
#print axioms Squares.Mark.cap_size
#print axioms Squares.Mark.not_line
#print axioms Squares.obstruction
#print axioms Squares.bent
#print axioms Squares.Example.proper
#print axioms Squares.Example.pieces
#print axioms Squares.Example.bipartite
#print axioms Squares.Example.size
#print axioms Squares.Example.outside
#print axioms Squares.Example.nonminimal
#print axioms Squares.restricted_false
#print axioms Squares.counterexample
#print axioms Squares.extra_edge
#print axioms Squares.Example.core_size
#print axioms Squares.Example.impossible
#print axioms Squares.Example.validate
#print axioms Squares.Example.missing
#print axioms Squares.Example.contains
#print axioms Squares.Example.critical
#print axioms Squares.Example.unique
#print axioms Squares.Example.minimal

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digraphs", "Source", "Turns", "Seed", "Attach", "Extend", "Strips", "Caps", "Witness", "CoreGraph", "Deletions", "Minimal"]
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
