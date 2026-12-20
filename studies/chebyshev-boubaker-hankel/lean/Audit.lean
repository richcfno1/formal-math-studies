import Common
import Augment
import Gram
import Riordan
import Tail
import Transfer
import Diagonal
import Source
import Polynomials
import Band
import Boundary
import Journal
import Bounds
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Periodic
open Boubaker

#print Boubaker.H
#print Boubaker.hankel
#print Boubaker.arr
#print Boubaker.g
#print Boubaker.f
#print Boubaker.B
#print Boubaker.D
#print Boubaker.P
#print Boubaker.T
#print Boubaker.Solves
#print Boubaker.d
#print Boubaker.den
#print Boubaker.num
#print Boubaker.expected
#print Boubaker.h
#print Boubaker.bounded
#print Boubaker.repeats
#check Boubaker.left
#check Boubaker.source
#check Boubaker.transform
#check Boubaker.MT
#check Boubaker.transfer
#check Boubaker.determinant
#check Boubaker.identity
#check Boubaker.conjecture
#check Boubaker.smallest
#check Boubaker.twelve
#check Boubaker.constant
#check Boubaker.classification
#print axioms Boubaker.compX
#print axioms Boubaker.compC
#print axioms Boubaker.truncEq
#print axioms Boubaker.vanish
#print axioms Boubaker.interp
#print axioms Boubaker.multiply
#print axioms Boubaker.ident
#print axioms Boubaker.dvdOne
#print axioms Boubaker.leftOne
#print axioms Boubaker.inverseUnique
#print axioms Boubaker.diagonalSeries
#print axioms Boubaker.diagEntry
#print axioms Boubaker.tailEq
#print axioms Boubaker.mono
#print axioms Boubaker.scale
#print axioms Boubaker.gramDet
#print axioms Boubaker.q_zero
#print axioms Boubaker.f_zero
#print axioms Boubaker.q_eq
#print axioms Boubaker.subst_inv
#print axioms Boubaker.left
#print axioms Boubaker.pair_inv
#print axioms Boubaker.source
#print axioms Boubaker.transform
#print axioms Boubaker.coeffs
#print axioms Boubaker.coefficient
#print axioms Boubaker.pdegree
#print axioms Boubaker.plead
#print axioms Boubaker.pzero
#print axioms Boubaker.cone
#print axioms Boubaker.pone
#print axioms Boubaker.eval
#print axioms Boubaker.prelation
#print axioms Boubaker.stepT
#print axioms Boubaker.stepM
#print axioms Boubaker.nextM
#print axioms Boubaker.MT
#print axioms Boubaker.reduce
#print axioms Boubaker.turn_val
#print axioms Boubaker.det_turn
#print axioms Boubaker.det_ext
#print axioms Boubaker.det_change
#print axioms Boubaker.middle
#print axioms Boubaker.edge
#print axioms Boubaker.bottom
#print axioms Boubaker.transfer
#print axioms Boubaker.solFour
#print axioms Boubaker.pick
#print axioms Boubaker.solves
#print axioms Boubaker.above
#print axioms Boubaker.tip
#print axioms Boubaker.determinant
#print axioms Boubaker.alternate
#print axioms Boubaker.diff
#print axioms Boubaker.waveFour
#print axioms Boubaker.recur
#print axioms Boubaker.identity
#print axioms Boubaker.conjecture
#print axioms Boubaker.init
#print axioms Boubaker.recurrence
#print axioms Boubaker.stepFour
#print axioms Boubaker.drift
#print axioms Boubaker.noDrift
#print axioms Boubaker.grows
#print axioms Boubaker.repeats.sub
#print axioms Boubaker.repeats.multiple
#print axioms Boubaker.repeats.modulo
#print axioms Boubaker.repeats.bound
#print axioms Boubaker.anti
#print axioms Boubaker.twelve
#print axioms Boubaker.smallest
#print axioms Boubaker.constant
#print axioms Boubaker.classification

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Common", "Augment", "Gram", "Riordan", "Tail", "Transfer", "Diagonal", "Source", "Polynomials", "Band", "Boundary", "Journal", "Bounds", "Periodic"]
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
