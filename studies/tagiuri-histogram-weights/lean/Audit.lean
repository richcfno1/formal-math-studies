import Basis
import Histogram
import Bound
import Match
import Strips
import Construction
import Optimal
import Journal
import Triangle
import Single
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Nested
open Tagiuri

#print Tagiuri.Pair
#print Tagiuri.Term
#print Tagiuri.offset
#print Tagiuri.left
#print Tagiuri.right
#print Tagiuri.expand
#print Tagiuri.factor
#print Tagiuri.coeff
#print Tagiuri.evalTerm
#print Tagiuri.endpoints
#print Tagiuri.hist
#print Tagiuri.mult
#print Tagiuri.weights
#print Tagiuri.tri
#print Tagiuri.rank
#print Tagiuri.spectrum
#print Tagiuri.seg
#print Tagiuri.neg
#print Tagiuri.indices
#print Tagiuri.Full
#print Tagiuri.Cross
#print Tagiuri.strip
#print Tagiuri.turn
#print Tagiuri.Covers
#print Tagiuri.Model
#print Tagiuri.seed
#print Tagiuri.extend
#print Tagiuri.stages
#print Tagiuri.complete
#print Tagiuri.design
#print Tagiuri.maximum
#print Tagiuri.Copy
#print Tagiuri.admissible
#print Tagiuri.allowed
#print Tagiuri.symbols
#print Tagiuri.allWeights
#print Tagiuri.Conjecture25
#print Tagiuri.family
#print Tagiuri.edge
#print Tagiuri.layer
#print Tagiuri.board
#print Tagiuri.cut
#print Tagiuri.fan
#print Tagiuri.Good
#print Tagiuri.hits
#print Tagiuri.keep
#print Tagiuri.pairs
#print Tagiuri.chain
#check Tagiuri.tagiuri
#check Tagiuri.expands
#check Tagiuri.formula
#check Tagiuri.mem_weights
#check Tagiuri.cost
#check Tagiuri.upper
#check Tagiuri.identity
#check Tagiuri.index_value
#check Tagiuri.distinct_indices
#check Tagiuri.no_zero
#check Tagiuri.extend_model
#check Tagiuri.covers_design
#check Tagiuri.optimal
#check Tagiuri.sharp
#check Tagiuri.valid
#check Tagiuri.bridge
#check Tagiuri.beyond
#check Tagiuri.journal
#check Tagiuri.board_nodup
#check Tagiuri.fan_weight
#check Tagiuri.single
#check Tagiuri.nested
#check Tagiuri.legitimate
#check Tagiuri.linear
#check Tagiuri.no_bound
#print axioms Tagiuri.tagiuri
#print axioms Tagiuri.expands
#print axioms Tagiuri.terms
#print axioms Tagiuri.one_more
#print axioms Tagiuri.formula
#print axioms Tagiuri.away
#print axioms Tagiuri.mem_weights
#print axioms Tagiuri.mult_append
#print axioms Tagiuri.twice
#print axioms Tagiuri.tri_step
#print axioms Tagiuri.le_rank
#print axioms Tagiuri.cheapest
#print axioms Tagiuri.budget
#print axioms Tagiuri.cost
#print axioms Tagiuri.upper
#print axioms Tagiuri.full_of_cross
#print axioms Tagiuri.length_full
#print axioms Tagiuri.index_value
#print axioms Tagiuri.distinct_indices
#print axioms Tagiuri.identity
#print axioms Tagiuri.seg_add
#print axioms Tagiuri.neg_add
#print axioms Tagiuri.merge
#print axioms Tagiuri.constants_in
#print axioms Tagiuri.no_zero
#print axioms Tagiuri.pieces
#print axioms Tagiuri.strip_mult
#print axioms Tagiuri.turn_cross
#print axioms Tagiuri.turn_mult
#print axioms Tagiuri.padding
#print axioms Tagiuri.model_two
#print axioms Tagiuri.model_three
#print axioms Tagiuri.extend_mult
#print axioms Tagiuri.extend_model
#print axioms Tagiuri.stages_model
#print axioms Tagiuri.central
#print axioms Tagiuri.enough
#print axioms Tagiuri.completion
#print axioms Tagiuri.design_cross
#print axioms Tagiuri.full_design
#print axioms Tagiuri.covers_design
#print axioms Tagiuri.rank_lt
#print axioms Tagiuri.optimal
#print axioms Tagiuri.one_pair
#print axioms Tagiuri.sharp
#print axioms Tagiuri.valid
#print axioms Tagiuri.flatten_hist
#print axioms Tagiuri.bridge
#print axioms Tagiuri.beyond
#print axioms Tagiuri.journal
#print axioms Tagiuri.good_board
#print axioms Tagiuri.board_nodup
#print axioms Tagiuri.cut_ok
#print axioms Tagiuri.board_size
#print axioms Tagiuri.frequency
#print axioms Tagiuri.incidence
#print axioms Tagiuri.fan_weight
#print axioms Tagiuri.fan_rich
#print axioms Tagiuri.single
#print axioms Tagiuri.nested
#print axioms Tagiuri.legitimate
#print axioms Tagiuri.linear
#print axioms Tagiuri.no_bound

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Histogram", "Bound", "Match", "Strips", "Construction", "Optimal", "Journal", "Triangle", "Single", "Nested"]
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
