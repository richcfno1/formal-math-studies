import Diagram
import Support
import Break
import Chain
import Energy
import Boxes
import Bands
import Padding
import Lower
import Charging
import Weights
import Upper
import Closure
import Limits
import Super
import Product
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Snellman
#print ConeCount.Concave
#print ConeCount.Part
#print ConeCount.count
#print ConeCount.Good
#print ConeCount.path
#print ConeCount.mass
#print ConeCount.energy
#print ConeCount.ClosedIdeal
#print ConeCount.Original
#print ConeCount.band
#print ConeCount.pool
#print ConeCount.cap
#print ConeCount.growth
#print ConeCount.sizeLog
#print ConeCount.price
#print ConeCount.weight
#print ConeCount.coding
#print ConeCount.error
#print ConeCount.Super
#print ConeCount.sc
#print ConeCount.Claim
#check ConeCount.support
#check ConeCount.touches
#check ConeCount.path_concave
#check ConeCount.faithful
#check ConeCount.chain_exists
#check ConeCount.comparison
#check ConeCount.recover
#check ConeCount.primitive_size
#check ConeCount.pool_size
#check ConeCount.row_bound
#check ConeCount.ordered
#check ConeCount.cheap
#check ConeCount.padded
#check ConeCount.many
#check ConeCount.lower
#check ConeCount.total_price
#check ConeCount.harmonic
#check ConeCount.field_weight
#check ConeCount.partition_sum
#check ConeCount.count_bound
#check ConeCount.upper
#check ConeCount.path_closed
#check ConeCount.ClosedIdeal.triples
#check ConeCount.closed_iff
#check ConeCount.original_count
#check ConeCount.bounded_error
#check ConeCount.log_correction
#check ConeCount.weak_exponent
#check ConeCount.divergence
#check ConeCount.jump_weight
#check ConeCount.full_prod
#check ConeCount.super_bound
#check ConeCount.separation
#check ConeCount.refuted
#print axioms ConeCount.bounded
#print axioms ConeCount.empty
#print axioms ConeCount.good_cons
#print axioms ConeCount.slope_lt
#print axioms ConeCount.ceiling
#print axioms ConeCount.rise_iff
#print axioms ConeCount.rise_bounds
#print axioms ConeCount.path_zero
#print axioms ConeCount.path_shift
#print axioms ConeCount.path_stop
#print axioms ConeCount.cost_le
#print axioms ConeCount.cost_at
#print axioms ConeCount.segment
#print axioms ConeCount.support
#print axioms ConeCount.touches
#print axioms ConeCount.path_concave
#print axioms ConeCount.Corner.unique
#print axioms ConeCount.below
#print axioms ConeCount.corner_path
#print axioms ConeCount.faithful
#print axioms ConeCount.segment_eq
#print axioms ConeCount.exists_corner
#print axioms ConeCount.chain_exists
#print axioms ConeCount.energy_shift
#print axioms ConeCount.rise_basic
#print axioms ConeCount.rise_pair
#print axioms ConeCount.triangle
#print axioms ConeCount.mass_cons
#print axioms ConeCount.comparison
#print axioms ConeCount.path_pos
#print axioms ConeCount.width_le
#print axioms ConeCount.height_le
#print axioms ConeCount.edge_le
#print axioms ConeCount.mass_eq
#print axioms ConeCount.recover
#print axioms ConeCount.box_card
#print axioms ConeCount.mem_primitive
#print axioms ConeCount.primitive_unique
#print axioms ConeCount.reciprocal_sum
#print axioms ConeCount.mult_count
#print axioms ConeCount.mult_total
#print axioms ConeCount.quotient_mem
#print axioms ConeCount.primitive_size
#print axioms ConeCount.band_size
#print axioms ConeCount.separated
#print axioms ConeCount.disjoint
#print axioms ConeCount.pool_size
#print axioms ConeCount.pool_good
#print axioms ConeCount.geometric
#print axioms ConeCount.scale_sum
#print axioms ConeCount.row_bound
#print axioms ConeCount.Good.nodup
#print axioms ConeCount.Good.set_inj
#print axioms ConeCount.ordered
#print axioms ConeCount.tail_cross
#print axioms ConeCount.cheap
#print axioms ConeCount.light
#print axioms ConeCount.padded
#print axioms ConeCount.many
#print axioms ConeCount.size_pos
#print axioms ConeCount.level
#print axioms ConeCount.level_size
#print axioms ConeCount.level_log
#print axioms ConeCount.level_count
#print axioms ConeCount.positive
#print axioms ConeCount.lower
#print axioms ConeCount.potential_step
#print axioms ConeCount.potential_bound
#print axioms ConeCount.price_step
#print axioms ConeCount.charge
#print axioms ConeCount.total_price
#print axioms ConeCount.harmonic
#print axioms ConeCount.quartic
#print axioms ConeCount.telescoping
#print axioms ConeCount.row_weight
#print axioms ConeCount.field_weight
#print axioms ConeCount.partition_sum
#print axioms ConeCount.segment_spec
#print axioms ConeCount.coding_inj
#print axioms ConeCount.coding_field
#print axioms ConeCount.count_bound
#print axioms ConeCount.optimized
#print axioms ConeCount.upper
#print axioms ConeCount.path_closed
#print axioms ConeCount.ClosedIdeal.dominated
#print axioms ConeCount.two_points
#print axioms ConeCount.ClosedIdeal.triples
#print axioms ConeCount.closed_iff
#print axioms ConeCount.original_count
#print axioms ConeCount.bounded_error
#print axioms ConeCount.log_limit
#print axioms ConeCount.size_limit
#print axioms ConeCount.negligible
#print axioms ConeCount.log_correction
#print axioms ConeCount.small_term
#print axioms ConeCount.weak_exponent
#print axioms ConeCount.divergence
#print axioms ConeCount.diff_anti
#print axioms ConeCount.diff_inj
#print axioms ConeCount.jumps_inj
#print axioms ConeCount.partial_sum
#print axioms ConeCount.jump_weight
#print axioms ConeCount.choose_prod
#print axioms ConeCount.head_prod
#print axioms ConeCount.tail_prod
#print axioms ConeCount.full_prod
#print axioms ConeCount.finite_geom
#print axioms ConeCount.sc_prod
#print axioms ConeCount.sc_bound
#print axioms ConeCount.super_bound
#print axioms ConeCount.separation
#print axioms ConeCount.refuted

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Diagram", "Support", "Break", "Chain", "Energy", "Boxes", "Bands", "Padding", "Lower", "Charging", "Weights", "Upper", "Closure", "Limits", "Super", "Product", "Snellman"]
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
