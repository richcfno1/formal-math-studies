import Game
import Cover
import Grid
import Stripes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Density
#print Penults.Board
#print Penults.Path
#print Penults.Win
#print Penults.Move
#print Penults.Terminal
#print Penults.Ult
#print Penults.Penult
#print Penults.Safe
#print Penults.neighbors
#print Penults.cover
#print Penults.Degree
#print Penults.Budget
#print Penults.Cell
#print Penults.Adj
#print Penults.Opp
#print Penults.middle
#print Penults.grid
#print Penults.Stripe
#print Penults.seed
#print Penults.Near
#print Penults.sizes
#print Penults.L
#print Penults.Conjecture3
#check Penults.terminal_iff
#check Penults.Penult.safe
#check Penults.Penult.reply
#check Penults.extend
#check Penults.closed_budget
#check Penults.trace_path
#check Penults.Penult.dominates
#check Penults.graph_bound
#check Penults.grid_degree
#check Penults.grid_full
#check Penults.lower
#check Penults.exists_penult
#check Penults.no_unit_penult
#check Penults.seed_safe
#check Penults.bridge
#check Penults.seed_extension
#check Penults.least
#check Penults.minimum_lower
#check Penults.minimum_upper
#check Penults.upper_linear
#check Penults.sharpened
#check Penults.conjecture3
#check Penults.density
#print axioms Penults.Path.left
#print axioms Penults.Path.right
#print axioms Penults.Path.join
#print axioms Penults.Path.reverse
#print axioms Penults.terminal_iff
#print axioms Penults.Penult.safe
#print axioms Penults.Penult.reply
#print axioms Penults.extend
#print axioms Penults.mem_cover
#print axioms Penults.neighbor_cover
#print axioms Penults.cover_insert
#print axioms Penults.Budget.grow
#print axioms Penults.closed_budget
#print axioms Penults.trace_path
#print axioms Penults.Penult.dominates
#print axioms Penults.graph_bound
#print axioms Penults.grid_adj
#print axioms Penults.grid_opp
#print axioms Penults.rim_iff
#print axioms Penults.grid_degree
#print axioms Penults.middle_size
#print axioms Penults.rim_size
#print axioms Penults.row_path
#print axioms Penults.grid_full
#print axioms Penults.lower
#print axioms Penults.empty_safe
#print axioms Penults.exists_penult
#print axioms Penults.no_unit_penult
#print axioms Penults.Stripe.near
#print axioms Penults.Stripe.adjacent
#print axioms Penults.stripe_path
#print axioms Penults.seed_safe
#print axioms Penults.bridge
#print axioms Penults.omit_pair
#print axioms Penults.stripe_region
#print axioms Penults.fringe_size
#print axioms Penults.last_size
#print axioms Penults.spaced_size
#print axioms Penults.seed_extension
#print axioms Penults.unit_convention
#print axioms Penults.least
#print axioms Penults.minimum_lower
#print axioms Penults.minimum_upper
#print axioms Penults.upper_linear
#print axioms Penults.sharpened
#print axioms Penults.conjecture3
#print axioms Penults.density

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Game", "Cover", "Grid", "Stripes", "Density"]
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
