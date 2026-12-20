import Family
import Affine
import Orders
import Grid
import Transport
import Residual
import Sharp
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Baseline

#print Cross.Valid
#print Cross.score
#print Cross.Conjecture
#print Cross.both
#print Cross.col
#print Cross.plus
#print Cross.minus
#print Cross.row
#print Cross.line
#print Cross.plane
#print Cross.Affine
#print Cross.baseline
#check Cross.counterexample
#check Cross.two
#check Cross.sharp
#check Cross.rigid
#check Cross.equality
#check Cross.exception
#check Cross.minimum_slack
#check Cross.runner_up
#check Cross.class_count
#check Cross.baseline_score
#check Cross.baseline_valid
#print axioms Cross.another
#print axioms Cross.Valid.many
#print axioms Cross.Valid.uniform
#print axioms Cross.Valid.apart
#print axioms Cross.Valid.meet
#print axioms Cross.Valid.distinct
#print axioms Cross.Valid.small
#print axioms Cross.Valid.blocks
#print axioms Cross.score_drop
#print axioms Cross.early_iff
#print axioms Cross.first_part
#print axioms Cross.early_le
#print axioms Cross.early_bound
#print axioms Cross.class_bound
#print axioms Cross.bollobas
#print axioms Cross.sym_word
#print axioms Cross.sym_const
#print axioms Cross.both_card
#print axioms Cross.six_card
#print axioms Cross.all_three
#print axioms Cross.mixed
#print axioms Cross.four_le
#print axioms Cross.meet_lines
#print axioms Cross.line_size
#print axioms Cross.line_inj
#print axioms Cross.line_const
#print axioms Cross.plane_valid
#print axioms Cross.plane_score
#print axioms Cross.counterexample
#print axioms Cross.completion
#print axioms Cross.grid_exists
#print axioms Cross.Grid.encode
#print axioms Cross.Grid.last
#print axioms Cross.Grid.encode_both
#print axioms Cross.rest_mem
#print axioms Cross.rest_sub
#print axioms Cross.rest_card
#print axioms Cross.rest_score
#print axioms Cross.pair_score
#print axioms Cross.count_rest
#print axioms Cross.full_rest
#print axioms Cross.Grid.twelve
#print axioms Cross.Grid.column
#print axioms Cross.Grid.rem_subset
#print axioms Cross.Grid.diagonal
#print axioms Cross.Grid.two_triples
#print axioms Cross.relabel_score
#print axioms Cross.relabel_valid
#print axioms Cross.transport
#print axioms Cross.affine_data
#print axioms Cross.restrict_family
#print axioms Cross.class_count
#print axioms Cross.pairs
#print axioms Cross.two
#print axioms Cross.pair_after
#print axioms Cross.rigid
#print axioms Cross.sharp
#print axioms Cross.equality
#print axioms Cross.exception
#print axioms Cross.minimum_slack
#print axioms Cross.complement
#print axioms Cross.pair_member
#print axioms Cross.pair_size
#print axioms Cross.baseline_count
#print axioms Cross.baseline_valid
#print axioms Cross.baseline_score
#print axioms Cross.runner_up

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Family", "Affine", "Orders", "Grid", "Transport", "Residual", "Sharp", "Baseline"]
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
