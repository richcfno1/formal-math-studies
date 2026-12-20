import Digits
import Duplicate
import Offset
import Rows
import Sieve
import Upper
import Config
import Recover
import Lower
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Answer

#print Vertical.Digits
#print Vertical.Mark
#print Vertical.Samples
#print Vertical.Multiple
#print Vertical.C
#print Vertical.R
#print Vertical.inflate
#print Vertical.Sieve.pairs
#print Vertical.Valid
#print Vertical.Upper.Readout
#check Vertical.counterexample
#check Vertical.transfer
#check Vertical.fraction
#check Vertical.positive
#check Vertical.lower
#check Vertical.upper
#check Vertical.order
#check Vertical.multiple_order
#check Vertical.multiple_lower
#check Vertical.faster
#check Vertical.no_constant
#print axioms Vertical.Digits.pos
#print axioms Vertical.Digits.shorten
#print axioms Vertical.Digits.lengthen
#print axioms Vertical.split_unique
#print axioms Vertical.Samples.coordinates_inj
#print axioms Vertical.crude
#print axioms Vertical.inflate_eq
#print axioms Vertical.inflate_inj
#print axioms Vertical.inflate_len
#print axioms Vertical.inflate_strict
#print axioms Vertical.duplicate
#print axioms Vertical.repeat_inj
#print axioms Vertical.transfer
#print axioms Vertical.Sieve.pair_spec
#print axioms Vertical.Sieve.step
#print axioms Vertical.Sieve.telescoping
#print axioms Vertical.Sieve.enough
#print axioms Vertical.Ready.head_eq
#print axioms Vertical.Ready.end_eq
#print axioms Vertical.Ready.fits
#print axioms Vertical.Ready.leftDigits
#print axioms Vertical.Ready.size
#print axioms Vertical.Ready.row_eq
#print axioms Vertical.Ready.gap
#print axioms Vertical.Ready.unique
#print axioms Vertical.Ready.source
#print axioms Vertical.inverse
#print axioms Vertical.residue_ok
#print axioms Vertical.splitPow
#print axioms Vertical.Valid.ready
#print axioms Vertical.Valid.mark
#print axioms Vertical.Valid.decade
#print axioms Vertical.Valid.primitive
#print axioms Vertical.Valid.unique
#print axioms Vertical.Lower.widths
#print axioms Vertical.Lower.inside
#print axioms Vertical.Lower.pack_inj
#print axioms Vertical.Lower.cell_size
#print axioms Vertical.Lower.count
#print axioms Vertical.lower
#print axioms Vertical.Upper.unique
#print axioms Vertical.Upper.nonzero
#print axioms Vertical.Upper.offset
#print axioms Vertical.Upper.coordinates
#print axioms Vertical.Upper.bound
#print axioms Vertical.Upper.exists_code
#print axioms Vertical.Upper.size
#print axioms Vertical.Upper.code_card
#print axioms Vertical.Upper.compress
#print axioms Vertical.upper
#print axioms Vertical.subcount
#print axioms Vertical.multiple_lower
#print axioms Vertical.fraction
#print axioms Vertical.positive
#print axioms Vertical.counterexample
#print axioms Vertical.order
#print axioms Vertical.multiple_order
#print axioms Vertical.faster
#print axioms Vertical.no_constant

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Digits", "Duplicate", "Offset", "Rows", "Sieve", "Upper", "Config", "Recover", "Lower", "Answer"]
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
