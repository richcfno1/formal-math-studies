import Basis
import Growth
import Gap
import Last
import Candidate
import Four
import Start
import Span
import Recurrence
import Maximum
import Seven
import Failure
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Lid

#print Lid.Legal
#print Lid.Rep
#print Lid.Source
#print Lid.build
#print Lid.band
#print Lid.term
#print Lid.chain
#print Lid.Four
#print Lid.Agreement
#print Lid.Safe
#print Lid.Conjecture29
#check Lid.ordered
#check Lid.construction
#check Lid.unique
#check Lid.grows
#check Lid.basic
#check Lid.gap
#check Lid.peel
#check Lid.forbid_top
#check Lid.step
#check Lid.unroll
#check Lid.dominates
#check Lid.only_pair
#check Lid.begins
#check Lid.small_band
#check Lid.transfer
#check Lid.four
#check Lid.span
#check Lid.agreement
#check Lid.formula
#check Lid.recurrence
#check Lid.maximum_unique
#check Lid.isolate
#check Lid.prefix_ok
#check Lid.before_failure
#check Lid.absent
#check Lid.both
#check Lid.exact_failure
#check Lid.journal
#check Lid.sharp_start
#check Lid.sharp_parameter
#check Lid.sharp_bound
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
#print axioms Lid.forbid_top
#print axioms Lid.reduce_goal
#print axioms Lid.low
#print axioms Lid.k0
#print axioms Lid.k1
#print axioms Lid.k2
#print axioms Lid.step
#print axioms Lid.unroll
#print axioms Lid.short_chain
#print axioms Lid.dominates
#print axioms Lid.start
#print axioms Lid.index_le
#print axioms Lid.initial
#print axioms Lid.pair
#print axioms Lid.only_pair
#print axioms Lid.jump0
#print axioms Lid.up_to_k
#print axioms Lid.jump1
#print axioms Lid.jump2
#print axioms Lid.begins
#print axioms Lid.k3
#print axioms Lid.k4
#print axioms Lid.k5
#print axioms Lid.k6
#print axioms Lid.k7
#print axioms Lid.small_band
#print axioms Lid.eight_small
#print axioms Lid.transfer
#print axioms Lid.four
#print axioms Lid.first_bound
#print axioms Lid.eight_chain
#print axioms Lid.span
#print axioms Lid.safe_of_span
#print axioms Lid.agreement
#print axioms Lid.formula
#print axioms Lid.recurrence
#print axioms Lid.attained
#print axioms Lid.strict_chain
#print axioms Lid.maximum_unique
#print axioms Lid.separated
#print axioms Lid.isolate
#print axioms Lid.near
#print axioms Lid.safe_seven
#print axioms Lid.prefix_ok
#print axioms Lid.before_failure
#print axioms Lid.remove
#print axioms Lid.tighten
#print axioms Lid.absent
#print axioms Lid.both
#print axioms Lid.exact_failure
#print axioms Lid.journal
#print axioms Lid.sharp_start
#print axioms Lid.sharp_parameter
#print axioms Lid.sharp_bound

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Growth", "Gap", "Last", "Candidate", "Four", "Start", "Span", "Recurrence", "Maximum", "Seven", "Failure", "Journal"]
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
