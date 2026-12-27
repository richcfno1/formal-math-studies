import Main

/-! Definition and proof dependency audit. -/

#print Herald.Station
#print Herald.Signal
#print Herald.muted
#print Herald.reads
#print Herald.orbit
#print Herald.kernel
#print Herald.cover
#print Herald.reach
#print Herald.separates
#print Herald.spans
#print Herald.price
#print Herald.spent
#print Herald.robust
#print Herald.active
#print Herald.fresh
#print Herald.dense
#print Herald.perfect
#print Herald.regular
#print Herald.Reading
#print Herald.display
#print Herald.fits
#print Herald.recover
#print Herald.peak
#print Herald.bill
#print Herald.half
#print Herald.small
#print Herald.close
#print Herald.bounded
#print Herald.controls
#print Herald.certificate
#print Herald.resolution
#print Herald.stable
#print Herald.Channel
#print Herald.observe
#print Herald.column
#print Herald.minimumBudget

#check Herald.vanish
#check Herald.interpretation
#check Herald.defeat
#check Herald.complement
#check Herald.saturation
#check Herald.lower
#check Herald.uniform_size
#check Herald.full_iff
#check Herald.necessary
#check Herald.sufficient
#check Herald.rigidity
#check Herald.optimum
#check Herald.correction
#check Herald.tradeoff
#check Herald.tariff_optimum
#check Herald.diameter
#check Herald.stability
#check Herald.linear_recovery
#check Herald.controlled
#check Herald.linear_iff
#check Herald.finite_iff
#check Herald.limited
#check Herald.limited_equality
#check Herald.bare_optimum
#check Herald.resource_law
#check Herald.optimal_design
#check Herald.noisy_design
#check Herald.fixed_limit

#print axioms Herald.transport
#print axioms Herald.shifted
#print axioms Herald.vanish
#print axioms Herald.interpretation
#print axioms Herald.exact_degree
#print axioms Herald.full_roots
#print axioms Herald.live
#print axioms Herald.two_copies
#print axioms Herald.double_zero
#print axioms Herald.different
#print axioms Herald.cover_mono
#print axioms Herald.reach_mono
#print axioms Herald.all_muted
#print axioms Herald.rank_bound
#print axioms Herald.defeat
#print axioms Herald.complement
#print axioms Herald.reach_empty
#print axioms Herald.joined
#print axioms Herald.singleton
#print axioms Herald.price_le
#print axioms Herald.cost_bound
#print axioms Herald.cost_diff
#print axioms Herald.cap
#print axioms Herald.need
#print axioms Herald.price_test
#print axioms Herald.whole
#print axioms Herald.enough
#print axioms Herald.remove
#print axioms Herald.erased
#print axioms Herald.cross
#print axioms Herald.survivors
#print axioms Herald.narrowed
#print axioms Herald.complement_large
#print axioms Herald.saturation
#print axioms Herald.subactive
#print axioms Herald.one_loss
#print axioms Herald.equal_one
#print axioms Herald.lower
#print axioms Herald.one_unit
#print axioms Herald.uniform_size
#print axioms Herald.fresh_sub
#print axioms Herald.member
#print axioms Herald.no_overlap
#print axioms Herald.attained_sub
#print axioms Herald.distinct
#print axioms Herald.full_iff
#print axioms Herald.packing
#print axioms Herald.sufficient
#print axioms Herald.minimal_subset
#print axioms Herald.necessary
#print axioms Herald.rigidity
#print axioms Herald.regular_cost
#print axioms Herald.regular_fresh
#print axioms Herald.build
#print axioms Herald.attain
#print axioms Herald.optimum
#print axioms Herald.shares
#print axioms Herald.exact_report
#print axioms Herald.self_report
#print axioms Herald.split_loss
#print axioms Herald.correction
#print axioms Herald.trimmed
#print axioms Herald.peak_pos
#print axioms Herald.crossing_count
#print axioms Herald.tradeoff
#print axioms Herald.discrete_minimum
#print axioms Herald.tariff
#print axioms Herald.quote
#print axioms Herald.tariff_optimum
#print axioms Herald.half_degree
#print axioms Herald.undo
#print axioms Herald.half_at
#print axioms Herald.half_bound
#print axioms Herald.shared_ball
#print axioms Herald.exact_close
#print axioms Herald.first_ball
#print axioms Herald.second_ball
#print axioms Herald.resolve
#print axioms Herald.force
#print axioms Herald.diameter
#print axioms Herald.stability
#print axioms Herald.observed
#print axioms Herald.nullspace
#print axioms Herald.linear_recovery
#print axioms Herald.embed
#print axioms Herald.row_bound
#print axioms Herald.controlled
#print axioms Herald.controls_mono
#print axioms Herald.must_span
#print axioms Herald.linear_iff
#print axioms Herald.uniform_radius
#print axioms Herald.finite_iff
#print axioms Herald.limited
#print axioms Herald.individual
#print axioms Herald.flat_cost
#print axioms Herald.limited_equality
#print axioms Herald.bare_lower
#print axioms Herald.indivisible
#print axioms Herald.bare_optimum
#print axioms Herald.resource_law
#print axioms Herald.optimal_design
#print axioms Herald.noisy_design
#print axioms Herald.fixed_limit
