import Shapes
import Strips
import Area
import Cells
import Mass
import Build
import Walls
import Wide
import Profiles
import Bad
import Solid
import Forms
import Upper
import Roots
import Deflate
import Asymptotic
import Literal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

import Journal
open Canyon

#print Canyon.touch
#print Canyon.Reach
#print Canyon.Poly
#print Canyon.Rule
#print Canyon.cube
#print Canyon.literalSet
#print Canyon.full
#print Canyon.solidSet
#print Canyon.actual
#print Canyon.pos
#print Canyon.peak
#print Canyon.rect
#print Canyon.vol
#print Canyon.cost
#print Canyon.strips
#print Canyon.model
#print Canyon.phi
#print Canyon.gold
#print Canyon.quart
#print Canyon.beta
#print Canyon.alpha
#check Canyon.literal_mem
#check Canyon.exact_count
#check Canyon.obstruction
#check Canyon.literal_refutation
#check Canyon.corrected
#check Canyon.conjecture13
#print axioms Canyon.cons_inj
#print axioms Canyon.mem_box
#print axioms Canyon.mem_le
#print axioms Canyon.peak_mem
#print axioms Canyon.peak_le_sum
#print axioms Canyon.len_le
#print axioms Canyon.vol_sym
#print axioms Canyon.cap_full
#print axioms Canyon.cap_low
#print axioms Canyon.side_bound
#print axioms Canyon.mem_lines
#print axioms Canyon.line_of_sum
#print axioms Canyon.mem_rect
#print axioms Canyon.cost_eq
#print axioms Canyon.mem_strips
#print axioms Canyon.ways_zero
#print axioms Canyon.split_strips
#print axioms Canyon.split_ways
#print axioms Canyon.choices_zero
#print axioms Canyon.choices_one
#print axioms Canyon.choices_two
#print axioms Canyon.sum_rev
#print axioms Canyon.ways0
#print axioms Canyon.ways1
#print axioms Canyon.ways2
#print axioms Canyon.comp
#print axioms Canyon.first
#print axioms Canyon.second
#print axioms Canyon.initials
#print axioms Canyon.trim_step
#print axioms Canyon.cap_extra
#print axioms Canyon.extra_sum
#print axioms Canyon.broad_bound
#print axioms Canyon.single_vol
#print axioms Canyon.double_vol
#print axioms Canyon.qpos
#print axioms Canyon.qle
#print axioms Canyon.decline
#print axioms Canyon.mass_bound
#print axioms Canyon.family_bound
#print axioms Canyon.box_count
#print axioms Canyon.box_mass
#print axioms Canyon.geom
#print axioms Canyon.basic_mass
#print axioms Canyon.trim_mass
#print axioms Canyon.suppress
#print axioms Canyon.sized_bound
#print axioms Canyon.wide_bound
#print axioms Canyon.cost_mass
#print axioms Canyon.large_l
#print axioms Canyon.short_bound
#print axioms Canyon.small_bound
#print axioms Canyon.bad_bound
#print axioms Canyon.recovers
#print axioms Canyon.forms_le
#print axioms Canyon.forms_exact
#print axioms Canyon.forms_fit
#print axioms Canyon.patch_size
#print axioms Canyon.main_lower
#print axioms Canyon.band_size
#print axioms Canyon.leftover_bound
#print axioms Canyon.reflect_mem
#print axioms Canyon.thin
#print axioms Canyon.main_upper
#print axioms Canyon.main_estimate
#print axioms Canyon.quart_fact
#print axioms Canyon.quart_exists
#print axioms Canyon.root_interval
#print axioms Canyon.root_eq
#print axioms Canyon.root_unique
#print axioms Canyon.coeffs
#print axioms Canyon.beta_bounds
#print axioms Canyon.coarse
#print axioms Canyon.decimal_bounds
#print axioms Canyon.golden
#print axioms Canyon.rec1
#print axioms Canyon.rec2
#print axioms Canyon.shrink
#print axioms Canyon.bound1
#print axioms Canyon.deflate
#print axioms Canyon.reduced
#print axioms Canyon.contract
#print axioms Canyon.bound2
#print axioms Canyon.model_min
#print axioms Canyon.basic_limit
#print axioms Canyon.approx
#print axioms Canyon.error_limit
#print axioms Canyon.three_terms
#print axioms Canyon.asymptotic
#print axioms Canyon.ht_in
#print axioms Canyon.ht_out
#print axioms Canyon.ht_peak
#print axioms Canyon.ht_pos
#print axioms Canyon.ht_side
#print axioms Canyon.ht_ext
#print axioms Canyon.ht_sum
#print axioms Canyon.stepBound
#print axioms Canyon.coord
#print axioms Canyon.bounded
#print axioms Canyon.literal_mem
#print axioms Canyon.axis_inj
#print axioms Canyon.wall_size
#print axioms Canyon.wall_mem
#print axioms Canyon.wall_inj
#print axioms Canyon.axis_zero
#print axioms Canyon.wall_connected
#print axioms Canyon.wall_poly
#print axioms Canyon.wall_coord
#print axioms Canyon.wall_rule
#print axioms Canyon.bent_mem
#print axioms Canyon.bent_bound
#print axioms Canyon.plane_distinct
#print axioms Canyon.wall_count
#print axioms Canyon.obstruction
#print axioms Canyon.literal_false
#print axioms Canyon.mem_pillar
#print axioms Canyon.mem_build
#print axioms Canyon.vol_card
#print axioms Canyon.bed
#print axioms Canyon.build_full
#print axioms Canyon.build_rule
#print axioms Canyon.build_poly
#print axioms Canyon.vertical
#print axioms Canyon.profile_iff
#print axioms Canyon.profile_pos
#print axioms Canyon.row_iff
#print axioms Canyon.col_iff
#print axioms Canyon.build_injective
#print axioms Canyon.fill
#print axioms Canyon.layer
#print axioms Canyon.project_peak
#print axioms Canyon.build_onto
#print axioms Canyon.exact_count
#print axioms Canyon.literal_growth
#print axioms Canyon.literal_refutation
#print axioms Canyon.corrected
#print axioms Canyon.conjecture13

-- Inspect private helpers and generated declarations as well as the named results.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let mods : List String := ["Shapes", "Strips", "Area", "Cells", "Mass", "Build", "Walls", "Wide", "Profiles", "Bad", "Solid", "Forms", "Upper", "Roots", "Deflate", "Asymptotic", "Literal", "Journal"]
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
