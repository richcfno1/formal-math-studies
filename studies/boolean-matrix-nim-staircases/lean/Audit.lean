import Matrix
import Defense
import Pairs
import Structure
import Triangle
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Unique
#print MatrixNim.Live
#print MatrixNim.trim
#print MatrixNim.mex
#print MatrixNim.gr
#print MatrixNim.Board
#print MatrixNim.Same
#print MatrixNim.Match
#print MatrixNim.Block
#print MatrixNim.dropPair
#print MatrixNim.History
#print MatrixNim.Works
#print MatrixNim.Defended
#print MatrixNim.Balance
#print MatrixNim.bag
#print MatrixNim.Full
#print MatrixNim.Thick
#print MatrixNim.Nested
#print MatrixNim.signature
#print MatrixNim.rect
#print MatrixNim.cell
#print MatrixNim.matrix
#print MatrixNim.upper
#print MatrixNim.partner
#print MatrixNim.adjacent
#print MatrixNim.idx
#print MatrixNim.Initial
#check MatrixNim.gr_zero
#check MatrixNim.Same.value
#check MatrixNim.trim_value
#check MatrixNim.local_sufficient
#check MatrixNim.winning
#check MatrixNim.defended_zero
#check MatrixNim.local_iff
#check MatrixNim.block_zero
#check MatrixNim.Match.balance
#check MatrixNim.Balance.pair
#check MatrixNim.pack
#check MatrixNim.thick_sufficient
#check MatrixNim.half_full
#check MatrixNim.thick_necessary
#check MatrixNim.ferrers_criterion
#check MatrixNim.cell_board
#check MatrixNim.in_square
#check MatrixNim.nested_upper
#check MatrixNim.adjacent_match
#check MatrixNim.adjacent_block
#check MatrixNim.conjecture_one
#check MatrixNim.row_constraint
#check MatrixNim.col_constraint
#check MatrixNim.next_pair
#check MatrixNim.complete_pairs
#check MatrixNim.unique_defense
#check MatrixNim.defended_iff
#print axioms MatrixNim.mem_trim
#print axioms MatrixNim.missing
#print axioms MatrixNim.mex_zero
#print axioms MatrixNim.gr_zero
#print axioms MatrixNim.Same.live
#print axioms MatrixNim.Same.erase
#print axioms MatrixNim.Same.value
#print axioms MatrixNim.trim_value
#print axioms MatrixNim.drop_lt
#print axioms MatrixNim.Match.drop
#print axioms MatrixNim.History.sub
#print axioms MatrixNim.History.matching
#print axioms MatrixNim.local_sufficient
#print axioms MatrixNim.winning
#print axioms MatrixNim.defended_zero
#print axioms MatrixNim.local_descent
#print axioms MatrixNim.local_iff
#print axioms MatrixNim.block_zero
#print axioms MatrixNim.two_less
#print axioms MatrixNim.Match.even
#print axioms MatrixNim.Match.balance
#print axioms MatrixNim.Balance.choose_pair
#print axioms MatrixNim.Balance.pair
#print axioms MatrixNim.pack
#print axioms MatrixNim.thick_sufficient
#print axioms MatrixNim.see
#print axioms MatrixNim.mate_tag
#print axioms MatrixNim.cover
#print axioms MatrixNim.half_full
#print axioms MatrixNim.thick_necessary
#print axioms MatrixNim.ferrers_criterion
#print axioms MatrixNim.cell_board
#print axioms MatrixNim.in_square
#print axioms MatrixNim.nested_upper
#print axioms MatrixNim.partner_inv
#print axioms MatrixNim.adjacent_match
#print axioms MatrixNim.adjacent_block
#print axioms MatrixNim.conjecture_one
#print axioms MatrixNim.index_eq
#print axioms MatrixNim.index_lt
#print axioms MatrixNim.index_ne
#print axioms MatrixNim.index_inv
#print axioms MatrixNim.row_constraint
#print axioms MatrixNim.col_constraint
#print axioms MatrixNim.free
#print axioms MatrixNim.next_pair
#print axioms MatrixNim.complete_pairs
#print axioms MatrixNim.unique_defense
#print axioms MatrixNim.defended_iff

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Matrix", "Defense", "Pairs", "Structure", "Triangle", "Unique"]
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
