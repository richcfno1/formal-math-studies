import Basis
import Bounds
import Prefix
import Square
import Chunks
import Witness
import Limit
import Journal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Sharp
open Trail

#print Trail.Z
#print Trail.loss
#print Trail.L
#print Trail.σ
#print Trail.trunc
#print Trail.α
#print Trail.len
#print Trail.η
#print Trail.digit
#print Trail.unequal
#print Trail.Largest
#print Trail.total
#print Trail.conjecture26
#print Trail.θ
#print Trail.first
#print Trail.fractional
#print Trail.disagreements
#check Trail.divisor
#check Trail.criterion
#check Trail.powerBound
#check Trail.prefix_iff
#check Trail.agreement
#check Trail.conjecture23
#check Trail.square_exact
#check Trail.gap
#check Trail.gap_test
#check Trail.total_eq
#check Trail.actual
#check Trail.counter
#check Trail.refutation
#check Trail.limit
#check Trail.first_eq
#check Trail.position
#check Trail.full_length
#check Trail.journal23
#check Trail.general_eta
#check Trail.match_test
#check Trail.sharp
#print axioms Trail.divisor
#print axioms Trail.maximal
#print axioms Trail.bounded
#print axioms Trail.loss_pos
#print axioms Trail.positive
#print axioms Trail.Llt
#print axioms Trail.listBound
#print axioms Trail.σ_le
#print axioms Trail.σ_pos
#print axioms Trail.legendre
#print axioms Trail.criterion
#print axioms Trail.ceiling
#print axioms Trail.trunc_lt
#print axioms Trail.trunc_max
#print axioms Trail.upper
#print axioms Trail.shift
#print axioms Trail.mass
#print axioms Trail.powerBound
#print axioms Trail.remove
#print axioms Trail.prefix_iff
#print axioms Trail.prefix_eq
#print axioms Trail.cutoff
#print axioms Trail.agreement
#print axioms Trail.conjecture23
#print axioms Trail.largest_den
#print axioms Trail.anti
#print axioms Trail.square_exact
#print axioms Trail.gap
#print axioms Trail.gap_test
#print axioms Trail.concatenate
#print axioms Trail.total_eq
#print axioms Trail.sq
#print axioms Trail.largest
#print axioms Trail.actual
#print axioms Trail.counter
#print axioms Trail.example26
#print axioms Trail.refutation
#print axioms Trail.digits_bound
#print axioms Trail.lower
#print axioms Trail.asymptotic
#print axioms Trail.logRatio
#print axioms Trail.limit
#print axioms Trail.first_eq
#print axioms Trail.position
#print axioms Trail.count_eq
#print axioms Trail.blocks
#print axioms Trail.full_length
#print axioms Trail.journal23
#print axioms Trail.general_eta
#print axioms Trail.match_test
#print axioms Trail.two_bad
#print axioms Trail.sharp

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Basis", "Bounds", "Prefix", "Square", "Chunks", "Witness", "Limit", "Journal", "Sharp"]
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
