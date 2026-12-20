import Rules
import Engine
import Layers
import Certificate
import Masks
import Bounds
import Address
import Sweep
import Witness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Results
import Selection

#print Slow.Step
#print Slow.Move
#print Slow.Selected
#check Slow.exact_move
#print Slow.Below
#check Slow.live.eq_1
#check Slow.live.eq_2
#check Slow.round_rule
#print Slow.sink
#print Slow.prior
#print Slow.Smith
#print Slow.remoteness
#check Slow.labelled
#print Slow.Critical
#print Slow.Claim
#check Slow.layer.eq_1
#check Slow.layer.eq_2
#print Slow.evenSeen
#print Slow.oddFree
#check Slow.survival
#check Slow.truncate
#check Slow.bounds
#print Slow.box
#print Slow.caps
#check Slow.address.eq_1
#check Slow.address.eq_2
#check Slow.sweep.eq_1
#check Slow.sweep.eq_2
#check Slow.sweep.eq_3
#check Slow.iteration.eq_1
#check Slow.iteration.eq_2
#print Slow.check
#check Slow.iteration_spec
#check Slow.bitmap
#print Slow.witness
#check Slow.unique_below
#check Slow.example_critical
#check Slow.refute
#check Slow.counterexamples

#print axioms Slow.Step.spend
#print axioms Slow.Step.length
#print axioms Slow.Step.zero
#print axioms Slow.Step.ident
#print axioms Slow.round_rule
#print axioms Slow.earlier
#print axioms Slow.live_bound
#print axioms Slow.exists_label
#print axioms Slow.in_round
#print axioms Slow.unique_label
#print axioms Slow.labelled
#print axioms Slow.selection
#print axioms Slow.exact_move
#print axioms Slow.even_rule
#print axioms Slow.free_rule
#print axioms Slow.separation
#print axioms Slow.bridge
#print axioms Slow.expanding
#print axioms Slow.shrinking
#print axioms Slow.sinks
#print axioms Slow.predecessors
#print axioms Slow.survival
#print axioms Slow.even_rank
#print axioms Slow.odd_rank
#print axioms Slow.descend
#print axioms Slow.budget
#print axioms Slow.Same.symm
#print axioms Slow.Same.shorter
#print axioms Slow.Same.respond
#print axioms Slow.same_layer
#print axioms Slow.lift_below
#print axioms Slow.coupled
#print axioms Slow.coupled_rev
#print axioms Slow.beyond
#print axioms Slow.stable
#print axioms Slow.truncate
#print axioms Slow.ceiling
#print axioms Slow.fill_iff
#print axioms Slow.scaled
#print axioms Slow.tile_high
#print axioms Slow.tile_iff
#print axioms Slow.mask_iff
#print axioms Slow.take_iff
#print axioms Slow.below_self
#print axioms Slow.downward
#print axioms Slow.sum_bound
#print axioms Slow.same_total
#print axioms Slow.binary
#print axioms Slow.width_step
#print axioms Slow.address_lt
#print axioms Slow.last_iff
#print axioms Slow.sweep_spec
#print axioms Slow.iteration_spec
#print Slow.segment
#print axioms Slow.segment_spec
#print axioms Slow.chain
#print axioms Slow.finish
#print axioms Slow.certified0
#print axioms Slow.range4
#print axioms Slow.certified4
#print axioms Slow.range8
#print axioms Slow.certified8
#print axioms Slow.range12
#print axioms Slow.certified12
#print axioms Slow.range17
#print axioms Slow.certified17
#print axioms Slow.range19
#print axioms Slow.certified19
#print axioms Slow.maskDifference
#print axioms Slow.bitmap
#print axioms Slow.difference
#print axioms Slow.isolation
#print axioms Slow.Step.snoc
#print axioms Slow.Step.snoc_take
#print axioms Slow.Step.reverse
#print axioms Slow.reverse_layer
#print axioms Slow.reverse_rank
#print axioms Slow.unique_below
#print axioms Slow.example_critical
#print axioms Slow.refute
#print axioms Slow.empty_layer
#print axioms Slow.empty_rank
#print axioms Slow.empty_critical
#print axioms Slow.counterexamples
#print axioms Slow.height_after
#print axioms Slow.few_tokens
#print axioms Slow.residual
#print axioms Slow.bounds

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Rules", "Engine", "Layers", "Selection", "Certificate", "Masks", "Bounds", "Address", "Sweep", "Witness", "Results"]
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
