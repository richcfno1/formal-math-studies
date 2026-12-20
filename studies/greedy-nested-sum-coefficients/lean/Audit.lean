import Polynomial
import Expansion
import Formula
import Exchange
import Adjacent
import Pruning
import Fried
import Local
import Criterion
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Example
#print Fried.Vec
#print Fried.row
#print Fried.P
#print Fried.C
#print Fried.pre
#print Fried.shape
#print Fried.slot
#print Fried.mass
#print Fried.cost
#print Fried.best
#print Fried.feasible
#print Fried.bump
#print Fried.lower
#print Fried.suffix
#print Fried.descending
#print Fried.eligible
#print Fried.pick
#print Fried.run
#print Fried.output
#print Fried.continuation
#print Fried.shift
#print Fried.stable
#print Fried.E
#print Fried.trial
#print Fried.A15
#check Fried.actual
#check Fried.recurrence
#check Fried.formula
#check Fried.positive_iff
#check Fried.exchange
#check Fried.greedy
#check Fried.backward
#check Fried.adjacent
#check Fried.tests
#check Fried.pruned_max
#check Fried.picked
#check Fried.initial
#check Fried.initial_score
#check Fried.zero_padding
#check Fried.always_moves
#check Fried.maximal
#check Fried.conjecture
#check Fried.all_best
#check Fried.local_global
#check Fried.tie_iff
#check Fried.comparison
#check Fried.extra_tie
#check Fried.correction
#print axioms Fried.actual
#print axioms Fried.advance
#print axioms Fried.recurrence
#print axioms Fried.pre_step
#print axioms Fried.bumped
#print axioms Fried.lowered
#print axioms Fried.restore
#print axioms Fried.pre_bump
#print axioms Fried.slot_bump
#print axioms Fried.slot_lower
#print axioms Fried.cost_pos
#print axioms Fried.cost_bump
#print axioms Fried.shape_bump
#print axioms Fried.shape_lower
#print axioms Fried.support
#print axioms Fried.cut_lower
#print axioms Fried.mass_step
#print axioms Fried.cut_last
#print axioms Fried.cut_step
#print axioms Fried.mass_vanish
#print axioms Fried.telescope
#print axioms Fried.all_cuts
#print axioms Fried.formula_step
#print axioms Fried.first_column
#print axioms Fried.formula
#print axioms Fried.positive_iff
#print axioms Fried.feasible_bump
#print axioms Fried.zero_best
#print axioms Fried.base_feasible
#print axioms Fried.remove
#print axioms Fried.exchange_mass
#print axioms Fried.exchange
#print axioms Fried.dominate
#print axioms Fried.greedy
#print axioms Fried.backward
#print axioms Fried.mass_adjacent
#print axioms Fried.adjacent
#print axioms Fried.prefer_left
#print axioms Fried.prefer_right
#print axioms Fried.tests
#print axioms Fried.sorted_bump
#print axioms Fried.pruned_max
#print axioms Fried.can_pick
#print axioms Fried.picked
#print axioms Fried.initial
#print axioms Fried.initial_score
#print axioms Fried.transfer
#print axioms Fried.run_spec
#print axioms Fried.zero_padding
#print axioms Fried.always_moves
#print axioms Fried.exists_run
#print axioms Fried.maximal
#print axioms Fried.conjecture
#print axioms Fried.best_feasible
#print axioms Fried.all_best
#print axioms Fried.find_crossing
#print axioms Fried.any_crossing
#print axioms Fried.shift_shape
#print axioms Fried.shift_ne
#print axioms Fried.pre_shift
#print axioms Fried.cost_shift
#print axioms Fried.shift_cost
#print axioms Fried.shift_mass
#print axioms Fried.shift_exchange
#print axioms Fried.closer
#print axioms Fried.direction
#print axioms Fried.local_global
#print axioms Fried.tie_iff
#print axioms Fried.comparison
#print axioms Fried.trial_eq
#print axioms Fried.E_good
#print axioms Fried.certified
#print axioms Fried.E_best
#print axioms Fried.extra_tie
#print axioms Fried.example_input
#print axioms Fried.example_value
#print axioms Fried.correction

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Polynomial", "Expansion", "Formula", "Exchange", "Adjacent", "Pruning", "Fried", "Local", "Criterion", "Example"]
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
