import Exponential
import Solution
import Riccati
import Jacobi
import Gamma
import Expansion
import Forms
import Coefficients
import ArrayEntries
import Increasing
import Regimes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open EulerGamma

#print EulerGamma.row
#print EulerGamma.E
#print EulerGamma.mulE
#print EulerGamma.invPow
#print EulerGamma.A
#print EulerGamma.D
#print EulerGamma.P
#print EulerGamma.B
#print EulerGamma.R
#print EulerGamma.J
#print EulerGamma.G
#print EulerGamma.M
#print EulerGamma.evaluate
#print EulerGamma.rev
#print EulerGamma.source
#print EulerGamma.result
#print EulerGamma.transformed
#print EulerGamma.input
#print EulerGamma.output
#print EulerGamma.PascalLike
#print EulerGamma.Prediction
#check EulerGamma.binomial
#check EulerGamma.natPower
#check EulerGamma.riccati
#check EulerGamma.homogeneousTransform
#check EulerGamma.rows
#check EulerGamma.gammaExpansion
#check EulerGamma.reverse_eval
#check EulerGamma.uniqueRow
#check EulerGamma.transformedEntry
#check EulerGamma.explicitEntry
#check EulerGamma.eventuallyNegative
#check EulerGamma.positive_iff
#check EulerGamma.rising_iff
#check EulerGamma.allNatural
#check EulerGamma.originalGF
#check EulerGamma.finalGF
#check EulerGamma.atOne
#check EulerGamma.barry
#check EulerGamma.triangular
#check EulerGamma.pascalEntry
#print axioms EulerGamma.coeffE
#print axioms EulerGamma.constE
#print axioms EulerGamma.addE
#print axioms EulerGamma.diffE
#print axioms EulerGamma.prod
#print axioms EulerGamma.zeroRow
#print axioms EulerGamma.stepRow
#print axioms EulerGamma.addRow
#print axioms EulerGamma.scaleRow
#print axioms EulerGamma.binomial
#print axioms EulerGamma.convolution
#print axioms EulerGamma.sol_one
#print axioms EulerGamma.solves
#print axioms EulerGamma.unique
#print axioms EulerGamma.invPow_one
#print axioms EulerGamma.diffPower
#print axioms EulerGamma.natPower
#print axioms EulerGamma.A_zero
#print axioms EulerGamma.diffA
#print axioms EulerGamma.expShift
#print axioms EulerGamma.constD
#print axioms EulerGamma.constR
#print axioms EulerGamma.Dunit
#print axioms EulerGamma.Rmul
#print axioms EulerGamma.rawD
#print axioms EulerGamma.expD
#print axioms EulerGamma.diffD
#print axioms EulerGamma.logD
#print axioms EulerGamma.riccati
#print axioms EulerGamma.translate
#print axioms EulerGamma.homogeneousTransform
#print axioms EulerGamma.diffB
#print axioms EulerGamma.constB
#print axioms EulerGamma.constJ
#print axioms EulerGamma.diffJ
#print axioms EulerGamma.rows
#print axioms EulerGamma.moments
#print axioms EulerGamma.symmetry
#print axioms EulerGamma.outside
#print axioms EulerGamma.nonneg
#print axioms EulerGamma.first
#print axioms EulerGamma.gamma_iff
#print axioms EulerGamma.integral
#print axioms EulerGamma.cellStep
#print axioms EulerGamma.pad
#print axioms EulerGamma.highSum
#print axioms EulerGamma.gammaExpansion
#print axioms EulerGamma.reverse_eval
#print axioms EulerGamma.blank
#print axioms EulerGamma.Hom.scale
#print axioms EulerGamma.Hom.add
#print axioms EulerGamma.Hom.swap
#print axioms EulerGamma.Hom.left
#print axioms EulerGamma.Hom.right
#print axioms EulerGamma.Hom.raise
#print axioms EulerGamma.Hom.both
#print axioms EulerGamma.simple
#print axioms EulerGamma.combine
#print axioms EulerGamma.evalPoly
#print axioms EulerGamma.coefficient
#print axioms EulerGamma.uniqueRow
#print axioms EulerGamma.homogeneousB
#print axioms EulerGamma.inverseTranslate
#print axioms EulerGamma.homogeneousP
#print axioms EulerGamma.sourceEval
#print axioms EulerGamma.resultEval
#print axioms EulerGamma.reflected
#print axioms EulerGamma.polyCoeff
#print axioms EulerGamma.transformedPoly
#print axioms EulerGamma.transformedEntry
#print axioms EulerGamma.expansionPoly
#print axioms EulerGamma.explicitEntry
#print axioms EulerGamma.edges
#print axioms EulerGamma.dominates
#print axioms EulerGamma.naturalEntry
#print axioms EulerGamma.binomStrict
#print axioms EulerGamma.rise
#print axioms EulerGamma.rowPositive
#print axioms EulerGamma.linearPath
#print axioms EulerGamma.gammaOne
#print axioms EulerGamma.second
#print axioms EulerGamma.quadratic
#print axioms EulerGamma.eventuallyNegative
#print axioms EulerGamma.positive_iff
#print axioms EulerGamma.rising_iff
#print axioms EulerGamma.allNatural
#print axioms EulerGamma.recover
#print axioms EulerGamma.input_eq
#print axioms EulerGamma.agrees
#print axioms EulerGamma.output_eq
#print axioms EulerGamma.originalGF
#print axioms EulerGamma.finalGF
#print axioms EulerGamma.diagonalD
#print axioms EulerGamma.atOne
#print axioms EulerGamma.pascal
#print axioms EulerGamma.barry
#print axioms EulerGamma.triangular
#print axioms EulerGamma.pascalGamma
#print axioms EulerGamma.pascalEntry

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Exponential", "Solution", "Riccati", "Jacobi", "Gamma", "Expansion", "Forms", "Coefficients", "ArrayEntries", "Increasing", "Regimes", "Journal"]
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
