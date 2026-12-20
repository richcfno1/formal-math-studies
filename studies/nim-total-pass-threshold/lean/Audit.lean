import Nim
import Moves
import Coordinates
import Game
import Classification
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Gates
#print PassThreshold.nim
#print PassThreshold.Cut
#print PassThreshold.Legal
#print PassThreshold.Lost
#print PassThreshold.gate
#print PassThreshold.Move
#print PassThreshold.P
#print PassThreshold.Predict
#print PassThreshold.Valid
#print PassThreshold.Boundary
#print PassThreshold.row
#print PassThreshold.Paired
#print PassThreshold.Marked
#print PassThreshold.Exact
#print PassThreshold.height
#check PassThreshold.split_lt
#check PassThreshold.reach
#check PassThreshold.Cut.isolate
#check PassThreshold.Lost_iff
#check PassThreshold.P_iff
#check PassThreshold.separated
#check PassThreshold.shifted
#check PassThreshold.accessible
#check PassThreshold.sufficient
#check PassThreshold.no_target
#check PassThreshold.necessary
#check PassThreshold.criterion
#check PassThreshold.one_pile
#check PassThreshold.two_piles
#check PassThreshold.three_piles
#check PassThreshold.many_piles
#check PassThreshold.classification
#check PassThreshold.conjecture_one
#check PassThreshold.zero_cutoff
#check PassThreshold.row_nim
#check PassThreshold.Cut.from_row
#check PassThreshold.row_unique
#check PassThreshold.independent
#check PassThreshold.has_target
#check PassThreshold.exact_paired
#check PassThreshold.arbitrary_gate
#check PassThreshold.specialize
#check PassThreshold.halved
#check PassThreshold.maximum_pile
#print axioms PassThreshold.xor_cancel
#print axioms PassThreshold.xor_eq
#print axioms PassThreshold.parity
#print axioms PassThreshold.toggle
#print axioms PassThreshold.xor_le
#print axioms PassThreshold.split_lt
#print axioms PassThreshold.nim_le
#print axioms PassThreshold.Cut.sum_lt
#print axioms PassThreshold.Cut.len
#print axioms PassThreshold.Cut.nim_ne
#print axioms PassThreshold.reach
#print axioms PassThreshold.Cut.isolate
#print axioms PassThreshold.Legal.lt
#print axioms PassThreshold.Legal.len
#print axioms PassThreshold.Lost_iff
#print axioms PassThreshold.P_iff
#print axioms PassThreshold.separated
#print axioms PassThreshold.shifted
#print axioms PassThreshold.accessible
#print axioms PassThreshold.sufficient
#print axioms PassThreshold.no_target
#print axioms PassThreshold.necessary
#print axioms PassThreshold.criterion
#print axioms PassThreshold.zero_nil
#print axioms PassThreshold.one_pile
#print axioms PassThreshold.two_piles
#print axioms PassThreshold.three_piles
#print axioms PassThreshold.zeros
#print axioms PassThreshold.many_piles
#print axioms PassThreshold.classification
#print axioms PassThreshold.conjecture_one
#print axioms PassThreshold.zero_cutoff
#print axioms PassThreshold.row_len
#print axioms PassThreshold.row_sum
#print axioms PassThreshold.row_nim
#print axioms PassThreshold.row_cut
#print axioms PassThreshold.Cut.rows
#print axioms PassThreshold.Cut.from_row
#print axioms PassThreshold.row_mark
#print axioms PassThreshold.row_unique
#print axioms PassThreshold.independent
#print axioms PassThreshold.has_target
#print axioms PassThreshold.paired_exact
#print axioms PassThreshold.far
#print axioms PassThreshold.exact_paired
#print axioms PassThreshold.arbitrary_gate
#print axioms PassThreshold.specialize
#print axioms PassThreshold.halved
#print axioms PassThreshold.maximum_pile

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Nim", "Moves", "Coordinates", "Game", "Classification", "Gates"]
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
