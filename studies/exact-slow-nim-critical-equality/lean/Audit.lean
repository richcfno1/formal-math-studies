import Game
import Truncate
import Delay
import Peeling
import Encoding
import Selection
import Drops
import Certificate
import Strategy
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Disproof
#print Critical.Pos
#print Critical.Pick
#print Critical.weight
#print Critical.Legal
#print Critical.after
#print Critical.plays
#print Critical.evens
#print Critical.score
#print Critical.R
#print Critical.CriticalAt
#print Critical.Conjecture1
#print Critical.DeadEnd
#print Critical.Direct
#print Critical.alive
#print Critical.Agree
#print Critical.witness
#print Critical.team
#print Critical.reserve
#print Critical.part
#print Critical.code
#print Critical.trim
#print Critical.crop
#print Critical.fits
#print Critical.choices
#print Critical.firsts
#print Critical.drops
#print Critical.starts
#print Critical.Valid
#print Critical.verify
#print Critical.checkReplies
#print Critical.checkStarts
#check Critical.R_eq
#check Critical.even_child
#check Critical.odd_child
#check Critical.all_odd
#check Critical.optimal
#check Critical.terminal
#check Critical.smith
#check Critical.preserve
#check Critical.CriticalAt.height
#check Critical.weight_lower
#check Critical.delayed
#check Critical.crop_code
#check Critical.key_legal
#check Critical.first_complete
#check Critical.starts_complete
#check Critical.Valid.cropped
#check Critical.step_valid
#check Critical.exclude
#check Critical.v10
#check Critical.start_check
#check Critical.witness_value
#check Critical.counterexample
#check Critical.strict_failure
#check Critical.conjecture1_false
#check Critical.remaining_bounds
#print axioms Critical.mem_plays
#print axioms Critical.weight_lt
#print axioms Critical.Legal.weight_eq
#print axioms Critical.Legal.smaller
#print axioms Critical.R_eq
#print axioms Critical.mem_values
#print axioms Critical.even_child
#print axioms Critical.all_odd
#print axioms Critical.odd_child
#print axioms Critical.optimal
#print axioms Critical.terminal
#print axioms Critical.weight_lower
#print axioms Critical.Agree.left
#print axioms Critical.Agree.right
#print axioms Critical.Agree.step
#print axioms Critical.Agree.back
#print axioms Critical.optimal_of_pos
#print axioms Critical.preserve
#print axioms Critical.CriticalAt.height
#print axioms Critical.even_layer
#print axioms Critical.odd_layer
#print axioms Critical.active_layer
#print axioms Critical.smith
#print axioms Critical.witness_size
#print axioms Critical.witness_cap
#print axioms Critical.teams
#print axioms Critical.enough
#print axioms Critical.round_reply
#print axioms Critical.paid
#print axioms Critical.play1
#print axioms Critical.play2
#print axioms Critical.delayed
#print axioms Critical.small
#print axioms Critical.parts
#print axioms Critical.fields
#print axioms Critical.read_fields
#print axioms Critical.read_low
#print axioms Critical.crop_code
#print axioms Critical.target_code
#print axioms Critical.one_level
#print axioms Critical.realize
#print axioms Critical.key_legal
#print axioms Critical.choices_complete
#print axioms Critical.first_complete
#print axioms Critical.stage_ge
#print axioms Critical.stage_zero
#print axioms Critical.stage_top
#print axioms Critical.change_at
#print axioms Critical.stage_step
#print axioms Critical.stage_weight
#print axioms Critical.stage_complete
#print axioms Critical.initial_eq
#print axioms Critical.starts_complete
#print axioms Critical.access
#print axioms Critical.Valid.cropped
#print axioms Critical.Valid.reply
#print axioms Critical.extract_reply
#print axioms Critical.base_valid
#print axioms Critical.step_valid
#print axioms Critical.extract_entry
#print axioms Critical.exclude
#print axioms Critical.v0
#print axioms Critical.v2
#print axioms Critical.v4
#print axioms Critical.v6
#print axioms Critical.v8
#print axioms Critical.v10
#print axioms Critical.start_check
#print axioms Critical.root_check
#print axioms Critical.witness_value
#print axioms Critical.counterexample
#print axioms Critical.strict_failure
#print axioms Critical.conjecture1_false
#print axioms Critical.remaining_bounds

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Game", "Truncate", "Delay", "Peeling", "Encoding", "Selection", "Drops", "Certificate", "Strategy", "Disproof"]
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
