import Basis
import Growth
import Gap
import DistanceTwo
import Last
import Envelope
import Recurrence
import Start
import Normal
import Binomial
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Lid

#print Lid.Legal
#print Lid.Rep
#print Lid.Source
#print Lid.build
#print Lid.band
#print Lid.room
#print Lid.Normal
#print Lid.select
#print Lid.W
#print Lid.formula
#print Lid.Conjecture28
#check Lid.ordered
#check Lid.construction
#check Lid.unique
#check Lid.grows
#check Lid.basic
#check Lid.gap
#check Lid.peel
#check Lid.two_sum
#check Lid.bounds
#check Lid.two_term
#check Lid.early
#check Lid.forbid_top
#check Lid.boundary
#check Lid.forced
#check Lid.propagate
#check Lid.recurrence
#check Lid.initial
#check Lid.jump
#check Lid.all_steps
#check Lid.legal
#check Lid.stable
#check Lid.greedy
#check Lid.recover
#check Lid.spectrum
#check Lid.explicit_terms
#check Lid.journal
#check Lid.normal_form
#print axioms Lid.ordered
#print axioms Lid.restrict
#print axioms Lid.sub
#print axioms Lid.congr_rep
#print axioms Lid.gap_exists
#print axioms Lid.construction
#print axioms Lid.unique
#print axioms Lid.pos
#print axioms Lid.missing
#print axioms Lid.smaller
#print axioms Lid.raise
#print axioms Lid.single
#print axioms Lid.grows
#print axioms Lid.mono
#print axioms Lid.add_last
#print axioms Lid.extend
#print axioms Lid.basic
#print axioms Lid.band_mem
#print axioms Lid.base_gain
#print axioms Lid.gap
#print axioms Lid.down
#print axioms Lid.empty_sum
#print axioms Lid.drop
#print axioms Lid.peel
#print axioms Lid.short
#print axioms Lid.two_distance
#print axioms Lid.two_sum
#print axioms Lid.bounds
#print axioms Lid.two_term
#print axioms Lid.early
#print axioms Lid.forbid_top
#print axioms Lid.reduce_goal
#print axioms Lid.boundary
#print axioms Lid.forced
#print axioms Lid.propagate
#print axioms Lid.recurrence
#print axioms Lid.start
#print axioms Lid.index_le
#print axioms Lid.initial
#print axioms Lid.jump
#print axioms Lid.room_lt
#print axioms Lid.all_steps
#print axioms Lid.legal
#print axioms Lid.shrink
#print axioms Lid.put
#print axioms Lid.stable
#print axioms Lid.greedy
#print axioms Lid.recover
#print axioms Lid.spectrum
#print axioms Lid.pad
#print axioms Lid.small_W
#print axioms Lid.pascal
#print axioms Lid.W_step
#print axioms Lid.ramp
#print axioms Lid.explicit_terms
#print axioms Lid.journal
#print axioms Lid.normal_form

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Growth", "Gap", "DistanceTwo", "Last", "Envelope", "Recurrence", "Start", "Normal", "Binomial", "Journal"]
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
