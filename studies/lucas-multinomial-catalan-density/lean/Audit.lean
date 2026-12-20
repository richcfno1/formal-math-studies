import Rank
import Layers
import Budget
import Periodic
import Sieve
import Lift
import Sparse
import Speed
import Integrality
import CeraResult
import Exceptional
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Saving
#print Cera.Sequence
#print Cera.Lucas
#print Cera.Regular
#print Cera.DeltaRegular
#print Cera.Appears
#print Cera.Ranked
#print Cera.Valid
#print Cera.fac
#print Cera.v
#print Cera.Ranked.d
#print Cera.hit
#print Cera.credit
#print Cera.Tower
#print Cera.count
#print Cera.DensityOne
#print Cera.Admissible
#print Cera.denominator
#print Cera.factorial
#print Cera.lucasnomial
#print Cera.catalan
#print Cera.multiple
#print Cera.PowerBound
#check Cera.Lucas.ranked
#check Cera.Ranked.factorial
#check Cera.Ranked.valuation
#check Cera.Tower.geometric
#check Cera.Tower.frequent
#check Cera.Admissible.cover
#check Cera.Valid.multiple_iff
#check Cera.simultaneous
#check Cera.general
#check Cera.conjecture28
#check Cera.Lucas.jump
#check Cera.Tower.windows
#check Cera.quantitative
#check Cera.power_saving
#print axioms Cera.cancel
#print axioms Cera.Lucas.coprime
#print axioms Cera.Lucas.back
#print axioms Cera.Lucas.reduce
#print axioms Cera.Lucas.period
#print axioms Cera.Lucas.adjacent
#print axioms Cera.Lucas.shift
#print axioms Cera.rank_of_period
#print axioms Cera.Lucas.ranked
#print axioms Cera.Valid.pos
#print axioms Cera.Valid.fac_pos
#print axioms Cera.dvd_fac
#print axioms Cera.Valid.fac_bound
#print axioms Cera.v_bound
#print axioms Cera.v_sum
#print axioms Cera.Valid.v_fac
#print axioms Cera.Ranked.pos
#print axioms Cera.Ranked.test
#print axioms Cera.Ranked.chain
#print axioms Cera.Ranked.large
#print axioms Cera.Ranked.escape
#print axioms Cera.Ranked.index
#print axioms Cera.Ranked.factorial
#print axioms Cera.last_residue
#print axioms Cera.split_layer
#print axioms Cera.surplus
#print axioms Cera.layer
#print axioms Cera.debt_sum
#print axioms Cera.Ranked.valuation
#print axioms Cera.mark_yes
#print axioms Cera.mark_no
#print axioms Cera.mark_nonneg
#print axioms Cera.mark_le_one
#print axioms Cera.mark_union
#print axioms Cera.mark_mono
#print axioms Cera.blocks
#print axioms Cera.misses_period
#print axioms Cera.misses_mono
#print axioms Cera.hit_block
#print axioms Cera.hit_kills
#print axioms Cera.last_blocks
#print axioms Cera.Ranked.tower
#print axioms Cera.Tower.contract_at
#print axioms Cera.Tower.contract
#print axioms Cera.Tower.geometric
#print axioms Cera.Tower.transfer
#print axioms Cera.Tower.tail
#print axioms Cera.Tower.frequent
#print axioms Cera.sparse_empty
#print axioms Cera.sparse.mono
#print axioms Cera.sparse.union
#print axioms Cera.sparse_bound
#print axioms Cera.Tower.sparse
#print axioms Cera.count_comp
#print axioms Cera.density_of_sparse
#print axioms Cera.Regular.admissible
#print axioms Cera.Valid.unpaid_sparse
#print axioms Cera.Valid.den_pos
#print axioms Cera.Valid.den_v
#print axioms Cera.Valid.vanish
#print axioms Cera.Admissible.cover
#print axioms Cera.Admissible.bad
#print axioms Cera.abs_factorial
#print axioms Cera.Valid.factorial_nonzero
#print axioms Cera.Valid.multiple_iff
#print axioms Cera.Admissible.exceptional
#print axioms Cera.simultaneous
#print axioms Cera.general
#print axioms Cera.conjecture28
#print axioms Cera.Lucas.addition
#print axioms Cera.Lucas.lift_pair
#print axioms Cera.Lucas.lift
#print axioms Cera.Lucas.jump
#print axioms Cera.Tower.select
#print axioms Cera.Tower.short_window
#print axioms Cera.Tower.windows
#print axioms Cera.power_empty
#print axioms Cera.PowerBound.mono
#print axioms Cera.PowerBound.union
#print axioms Cera.power_finite
#print axioms Cera.Tower.power
#print axioms Cera.Regular.unpaid
#print axioms Cera.Regular.exceptions
#print axioms Cera.quantitative
#print axioms Cera.count_shift
#print axioms Cera.PowerBound.saving
#print axioms Cera.power_saving

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Rank", "Layers", "Budget", "Periodic", "Sieve", "Lift", "Sparse", "Speed", "Integrality", "CeraResult", "Exceptional", "Saving"]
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
