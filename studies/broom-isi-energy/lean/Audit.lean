import Energy
import BroomMatrix
import Arms
import Blocks
import Intervals
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Counterexample

#print ISI.Vertex
#print ISI.arm
#print ISI.raw
#print ISI.adj
#print ISI.deg
#print ISI.wt
#print ISI.mat
#print ISI.value
#print ISI.energy
#print ISI.Eigen
#print ISI.Frame
#print ISI.shift
#print ISI.poly
#print ISI.Cert
#print ISI.Monotonicity
#check ISI.multiplicities
#check ISI.bounds₂
#check ISI.bounds₃
#check ISI.witness
#check ISI.reverse_gap
#check ISI.counterexample
#check ISI.strict_counterexample
#print axioms ISI.unequal
#print axioms ISI.positive
#print axioms ISI.diagonal_value
#print axioms ISI.basis_value
#print axioms ISI.symm
#print axioms ISI.loop
#print axioms ISI.count
#print axioms ISI.block_symm
#print axioms ISI.weights
#print axioms ISI.actual₂
#print axioms ISI.actual₃
#print axioms ISI.mode_start
#print axioms ISI.mode_orth
#print axioms ISI.action
#print axioms ISI.factored
#print axioms ISI.block_action
#print axioms ISI.lift
#print axioms ISI.collect
#print axioms ISI.combine
#print axioms ISI.root₂
#print axioms ISI.root₃
#print axioms ISI.contrast_live
#print axioms ISI.contrast_root
#print axioms ISI.contrast_orth
#print axioms ISI.basis_eigen
#print axioms ISI.continuous_cubic
#print axioms ISI.continuous_quartic
#print axioms ISI.bracket
#print axioms ISI.bounds2pos
#print axioms ISI.bounds2neg
#print axioms ISI.bounds3pos
#print axioms ISI.bounds3neg
#print axioms ISI.bounds₂
#print axioms ISI.bounds₃
#print axioms ISI.multiplicities
#print axioms ISI.reverse_gap
#print axioms ISI.witness
#print axioms ISI.counterexample
#print axioms ISI.strict_counterexample

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Energy", "BroomMatrix", "Arms", "Blocks", "Intervals", "Counterexample"]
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
