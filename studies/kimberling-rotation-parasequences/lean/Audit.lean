import Greedy
import Coverage
import Rotation
import Pell
import Quadratic
import Example
import Kimberling
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Coprime
#print Para.Run
#print Para.Free
#print Para.riffle
#print Para.left
#print Para.right
#print Para.z
#print Para.selector
#print Para.link
#print Para.root
#print Para.sample
#print Para.Mex
#print Para.Literal
#check Para.well_defined
#check Para.unique
#check Para.Run.grow
#check Para.Run.cover
#check Para.printed
#check Para.example21
#check Para.all_rotations
#check Para.quadratic
#check Para.example22
#check Para.kimberling
#print axioms Para.Rich.available
#print axioms Para.riffle_spec
#print axioms Para.canonical
#print axioms Para.Run.best
#print axioms Para.unique
#print axioms Para.well_defined
#print axioms Para.Run.grow
#print axioms Para.Run.spare
#print axioms Para.Run.pair_bound
#print axioms Para.Run.cover
#print axioms Para.unbounded_reserve
#print axioms Para.z_bounds
#print axioms Para.link_iff
#print axioms Para.selector_binary
#print axioms Para.small_shift
#print axioms Para.near_zero
#print axioms Para.low_after
#print axioms Para.rotation_rich
#print axioms Para.small_shield
#print axioms Para.rotation_complete
#print axioms Para.Pell.next
#print axioms Para.Pell.small
#print axioms Para.pell_grid
#print axioms Para.root_sq
#print axioms Para.root_lower
#print axioms Para.root_upper
#print axioms Para.rotation_gap
#print axioms Para.Pell.error
#print axioms Para.point_bounds
#print axioms Para.Pell.residue
#print axioms Para.Pell.cell
#print axioms Para.Pell.grid
#print axioms Para.quadratic
#print axioms Para.floor_exact
#print axioms Para.test_correct
#print axioms Para.checked_table
#print axioms Para.printed
#print axioms Para.Mex.unique
#print axioms Para.literal_exists
#print axioms Para.literal_solution
#print axioms Para.literal_omits_three
#print axioms Para.index_side
#print axioms Para.example22
#print axioms Para.all_rotations
#print axioms Para.kimberling
#print axioms Para.c_rich
#print axioms Para.c_iff
#print axioms Para.coprime_reserve
#print axioms Para.example21

#check Para.literal_omits_three

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Greedy", "Coverage", "Rotation", "Pell", "Quadratic", "Example", "Kimberling", "Coprime"]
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
