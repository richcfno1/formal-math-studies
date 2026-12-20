import Words
import Differences
import Mass
import Signs
import Canonical
import Recurrence
import Thresholds
import Transforms
import WallCount
import Columns
import Support
import Sharp
import Plateau
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Fixed

#print Water.Word
#print Water.height
#print Water.left
#print Water.right
#print Water.depth
#print Water.high
#print Water.Weight
#print Water.Exchangeable
#print Water.total
#print Water.tail
#print Water.g
#print Water.Conjecture
#print Water.pattern
#print Water.A
#print Water.delta
#print Water.Profile
#print Water.Signs
#print Water.StrictSigns
#print Water.transform
#print Water.walls
#print Water.Possible
#print Water.Active
#print Water.Peak
#print Water.fixed
#print Water.countOK
#check Water.main
#check Water.all_columns
#check Water.bridge
#check Water.uniform
#check Water.depth_iff
#check Water.strict_total
#check Water.strict_tail
#check Water.tail_signs
#check Water.tail_identity
#check Water.recurrence
#check Water.Profile.formula
#check Water.odd_gap
#check Water.transform_signs
#check Water.strict_transform
#check Water.threshold_support
#check Water.even_exact
#check Water.odd_exact
#check Water.peak_iff
#check Water.fixed_peak
#check Water.plateau
#print axioms Water.depth_iff
#print axioms Water.depth_bound
#print axioms Water.mass_eq
#print axioms Water.mass_nonneg
#print axioms Water.mass_pos
#print axioms Water.dry_iff
#print axioms Water.inclusion
#print axioms Water.pattern_zero
#print axioms Water.high_perm
#print axioms Water.left_event
#print axioms Water.right_event
#print axioms Water.both_event
#print axioms Water.tail_identity
#print axioms Water.low
#print axioms Water.upper
#print axioms Water.untouched
#print axioms Water.recurrence
#print axioms Water.pattern_pos
#print axioms Water.Profile.symmetry
#print axioms Water.Profile.antitone
#print axioms Water.Profile.decreasing
#print axioms Water.Profile.formula
#print axioms Water.Profile.even_formula
#print axioms Water.Profile.odd_formula
#print axioms Water.Profile.signs
#print axioms Water.Profile.strict
#print axioms Water.StrictSigns.grow
#print axioms Water.StrictSigns.compare
#print axioms Water.tail_signs
#print axioms Water.strict_tail
#print axioms Water.odd_gap
#print axioms Water.layers
#print axioms Water.layer_sum
#print axioms Water.array_step
#print axioms Water.array_nonneg
#print axioms Water.transform_signs
#print axioms Water.strict_transform
#print axioms Water.total_signs
#print axioms Water.strict_total
#print axioms Water.uniform
#print axioms Water.bridge
#print axioms Water.all_columns
#print axioms Water.paper
#print axioms Water.main
#print axioms Water.walls_perm
#print axioms Water.walls_complete
#print axioms Water.mass_witness
#print axioms Water.advance
#print axioms Water.finish
#print axioms Water.mark_pivot
#print axioms Water.supports
#print axioms Water.threshold_support
#print axioms Water.available
#print axioms Water.even_strict
#print axioms Water.odd_strict
#print axioms Water.even_exact
#print axioms Water.odd_exact
#print axioms Water.rise
#print axioms Water.Signs.nondecreasing
#print axioms Water.Signs.reduce
#print axioms Water.closer
#print axioms Water.peak_iff
#print axioms Water.fixed_nonneg
#print axioms Water.fixed_exchange
#print axioms Water.fixed_possible
#print axioms Water.fixed_active
#print axioms Water.fixed_peak
#print axioms Water.plateau

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Words", "Differences", "Mass", "Signs", "Canonical", "Recurrence", "Thresholds", "Transforms", "WallCount", "Columns", "Support", "Sharp", "Plateau", "Fixed"]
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
