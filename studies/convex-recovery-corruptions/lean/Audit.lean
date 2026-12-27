import Main

/-! Core definitions, statements and axiom dependencies. -/

#print Recovery.UnitI
#print Recovery.Sites
#print Recovery.Errors
#print Recovery.Shape
#print Recovery.slopes
#print Recovery.cone
#print Recovery.raised
#print Recovery.risk
#print Recovery.Fits
#print Recovery.Rule
#print Recovery.Valid
#print Recovery.Recover
#print Recovery.Diameter
#print Recovery.values
#print Recovery.center
#print Recovery.Covered
#print Recovery.Robust
#print Recovery.active
#print Recovery.Split
#print Recovery.Boundary
#print Recovery.gap
#print Recovery.Cross
#print Recovery.root
#print Recovery.lo
#print Recovery.hi
#print Recovery.Local
#print Recovery.Test
#print Recovery.three
#print Recovery.nodes
#print Recovery.widths
#print Recovery.budget
#print Recovery.Grid
#print Recovery.Layout
#print Recovery.Blocks
#print Recovery.Separated
#print Recovery.Spacing
#print Recovery.radius
#print Recovery.anchor
#print Recovery.slack
#print Recovery.capacity
#print Recovery.start
#print Recovery.jump
#print Recovery.offset
#print Recovery.design
#print Recovery.CanDo
#print Recovery.Plan
#print Recovery.mirror
#print Recovery.count
#print Recovery.fee
#print Recovery.BoxTest
#print Recovery.roof
#print Recovery.Within
#print Recovery.Repair
#print Recovery.spread
#print Recovery.anchored
#print Recovery.Near
#print Recovery.base
#print Recovery.Distinct
#print Recovery.Strictly
#print Recovery.drift
#print Recovery.price

#check Recovery.Shape.support
#check Recovery.Shape.maximum
#check Recovery.line
#check Recovery.shape_cone
#check Recovery.shape_raised
#check Recovery.risk_left
#check Recovery.risk_right
#check Recovery.risk_nonneg
#check Recovery.Recover.diameter
#check Recovery.Diameter.bound
#check Recovery.Diameter.center
#check Recovery.recover_iff
#check Recovery.split_two
#check Recovery.indistinguishable
#check Recovery.Robust.diameter
#check Recovery.margin
#check Recovery.Diameter.robust
#check Recovery.recovery
#check Recovery.impossible
#check Recovery.Split.low
#check Recovery.Split.high
#check Recovery.Covered.boundary
#check Recovery.uncovered_gap
#check Recovery.Covered.cross
#check Recovery.covered_iff
#check Recovery.quadratic
#check Recovery.Split.positive
#check Recovery.Local.cross
#check Recovery.shorten
#check Recovery.cross_iff
#check Recovery.finite_test
#check Recovery.finite_deletions
#check Recovery.nodes_ok
#check Recovery.widths_ok
#check Recovery.all_active
#check Recovery.triple_covered
#check Recovery.triple_sharp
#check Recovery.select_site
#check Recovery.Robust.layout
#check Recovery.Layout.robust
#check Recovery.stride
#check Recovery.quotient
#check Recovery.Blocks.size
#check Recovery.Blocks.last
#check Recovery.Blocks.inside
#check Recovery.Layout.iterate
#check Recovery.pinned
#check Recovery.radius_iff
#check Recovery.lower
#check Recovery.offset_mono
#check Recovery.offset_step
#check Recovery.design_separated
#check Recovery.design_grid
#check Recovery.capacity_bound
#check Recovery.design_layout
#check Recovery.construct
#check Recovery.design_iff
#check Recovery.Plan.swap
#check Recovery.Plan.upper
#check Recovery.Plan.lower
#check Recovery.count_le
#check Recovery.count_triangle
#check Recovery.fee_triangle
#check Recovery.fee_zero
#check Recovery.Plan.increment
#check Recovery.Plan.of_bounds
#check Recovery.roof_le
#check Recovery.le_roof
#check Recovery.Plan.le_roof
#check Recovery.BoxTest.completion
#check Recovery.completion_iff
#check Recovery.repair_iff
#check Recovery.design_plan
#check Recovery.anchored_plan
#check Recovery.spread_at
#check Recovery.Plan.spread
#check Recovery.near_iff
#check Recovery.zero_spacing
#check Recovery.base_id
#check Recovery.radius_zero
#check Recovery.Grid.sep
#check Recovery.free_iff
#check Recovery.forced
#check Recovery.Separated.distinct
#check Recovery.small_spacing
#check Recovery.distinct_iff
#check Recovery.design_free
#check Recovery.level_bound
#check Recovery.difference
#check Recovery.drift_nonneg
#check Recovery.spread_bound
#check Recovery.fee_free
#check Recovery.stability
#check Recovery.sharp_constant
#check Recovery.threshold
#check Recovery.optimal
#check Recovery.separated
#check Recovery.unrestricted
#check Recovery.uniform_stability

#print axioms Recovery.Shape.support
#print axioms Recovery.Shape.maximum
#print axioms Recovery.line
#print axioms Recovery.shape_cone
#print axioms Recovery.shape_raised
#print axioms Recovery.risk_left
#print axioms Recovery.risk_right
#print axioms Recovery.risk_nonneg
#print axioms Recovery.Recover.diameter
#print axioms Recovery.Diameter.bound
#print axioms Recovery.Diameter.center
#print axioms Recovery.recover_iff
#print axioms Recovery.split_two
#print axioms Recovery.indistinguishable
#print axioms Recovery.Robust.diameter
#print axioms Recovery.margin
#print axioms Recovery.Diameter.robust
#print axioms Recovery.recovery
#print axioms Recovery.impossible
#print axioms Recovery.Split.low
#print axioms Recovery.Split.high
#print axioms Recovery.Covered.boundary
#print axioms Recovery.uncovered_gap
#print axioms Recovery.Covered.cross
#print axioms Recovery.covered_iff
#print axioms Recovery.quadratic
#print axioms Recovery.Split.positive
#print axioms Recovery.Local.cross
#print axioms Recovery.shorten
#print axioms Recovery.cross_iff
#print axioms Recovery.finite_test
#print axioms Recovery.finite_deletions
#print axioms Recovery.nodes_ok
#print axioms Recovery.widths_ok
#print axioms Recovery.all_active
#print axioms Recovery.triple_covered
#print axioms Recovery.triple_sharp
#print axioms Recovery.select_site
#print axioms Recovery.Robust.layout
#print axioms Recovery.Layout.robust
#print axioms Recovery.stride
#print axioms Recovery.quotient
#print axioms Recovery.Blocks.size
#print axioms Recovery.Blocks.last
#print axioms Recovery.Blocks.inside
#print axioms Recovery.Layout.iterate
#print axioms Recovery.pinned
#print axioms Recovery.radius_iff
#print axioms Recovery.lower
#print axioms Recovery.offset_mono
#print axioms Recovery.offset_step
#print axioms Recovery.design_separated
#print axioms Recovery.design_grid
#print axioms Recovery.capacity_bound
#print axioms Recovery.design_layout
#print axioms Recovery.construct
#print axioms Recovery.design_iff
#print axioms Recovery.Plan.swap
#print axioms Recovery.Plan.upper
#print axioms Recovery.Plan.lower
#print axioms Recovery.count_le
#print axioms Recovery.count_triangle
#print axioms Recovery.fee_triangle
#print axioms Recovery.fee_zero
#print axioms Recovery.Plan.increment
#print axioms Recovery.Plan.of_bounds
#print axioms Recovery.roof_le
#print axioms Recovery.le_roof
#print axioms Recovery.Plan.le_roof
#print axioms Recovery.BoxTest.completion
#print axioms Recovery.completion_iff
#print axioms Recovery.repair_iff
#print axioms Recovery.design_plan
#print axioms Recovery.anchored_plan
#print axioms Recovery.spread_at
#print axioms Recovery.Plan.spread
#print axioms Recovery.near_iff
#print axioms Recovery.zero_spacing
#print axioms Recovery.base_id
#print axioms Recovery.radius_zero
#print axioms Recovery.Grid.sep
#print axioms Recovery.free_iff
#print axioms Recovery.forced
#print axioms Recovery.Separated.distinct
#print axioms Recovery.small_spacing
#print axioms Recovery.distinct_iff
#print axioms Recovery.design_free
#print axioms Recovery.level_bound
#print axioms Recovery.difference
#print axioms Recovery.drift_nonneg
#print axioms Recovery.spread_bound
#print axioms Recovery.fee_free
#print axioms Recovery.stability
#print axioms Recovery.sharp_constant
#print axioms Recovery.threshold
#print axioms Recovery.optimal
#print axioms Recovery.separated
#print axioms Recovery.unrestricted
#print axioms Recovery.uniform_stability
