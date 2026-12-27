import Main

/-! Definitions, main statements and complete theorem dependency audit. -/

#print Kemeny.Law
#print Kemeny.wt
#print Kemeny.Hits
#print Kemeny.roots
#print Kemeny.Tour
#print Kemeny.change
#print Kemeny.pairs
#print Kemeny.oneMass
#print Kemeny.twoMass
#print Kemeny.excess
#print Kemeny.cost
#print Kemeny.supported
#print Kemeny.Irreducible
#print Kemeny.twins
#print Kemeny.OneShort
#print Kemeny.odds
#print Kemeny.price
#print Kemeny.bill
#print Kemeny.Tight
#print Kemeny.bypass
#print Kemeny.radius
#print Kemeny.Worst
#print Kemeny.cut
#print Kemeny.jump
#print Kemeny.forestPoly
#print Kemeny.constant
#print Kemeny.retained
#print Kemeny.otherOdds
#print Kemeny.rowTV
#print Kemeny.pinned
#print Kemeny.shift
#print Kemeny.Stationary
#print Kemeny.Passage
#print Kemeny.meanTimes
#print Kemeny.survival
#print Kemeny.forward
#print Kemeny.backward
#print Kemeny.triangle
#print Kemeny.targetTime

#check Kemeny.random_target_stability
#check Kemeny.stability
#check Kemeny.minimax_tv
#check Kemeny.minimax_odds
#check Kemeny.sharp_profile
#check Kemeny.worst_iff
#check Kemeny.tight_iff
#check Kemeny.triangle_iff
#check Kemeny.triangle_threshold
#check Kemeny.triangle_range
#check Kemeny.endpoint_iff
#check Kemeny.majority_tour
#check Kemeny.majority_boundary
#check Kemeny.weighted_stability
#check Kemeny.refined_stability
#check Kemeny.minimum_only
#check Kemeny.change_inj
#check Kemeny.oneMass_pos_iff
#check Kemeny.cut_det
#check Kemeny.forest_coeff
#check Kemeny.constant_trace
#check Kemeny.exists_stationary
#check Kemeny.passage_average
#check Kemeny.random_target

-- Base
#print axioms Kemeny.mem_roots

-- Mutation
#print axioms Kemeny.root_closed_iff
#print axioms Kemeny.root_forward
#print axioms Kemeny.change_self
#print axioms Kemeny.change_ne
#print axioms Kemeny.keep_root
#print axioms Kemeny.roots_subset_image
#print axioms Kemeny.roots_injOn
#print axioms Kemeny.Tour.bijective
#print axioms Kemeny.change_root
#print axioms Kemeny.change_omits
#print axioms Kemeny.change_bounds
#print axioms Kemeny.change_inj

-- Moments
#print axioms Kemeny.hit_pair_of_root
#print axioms Kemeny.hit_pair_iff
#print axioms Kemeny.pairs_eq
#print axioms Kemeny.cost_bound
#print axioms Kemeny.wt_nonneg
#print axioms Kemeny.total_cost
#print axioms Kemeny.excess_nonneg

-- Charging
#print axioms Kemeny.mem_supported
#print axioms Kemeny.step_pos
#print axioms Kemeny.cost_tour
#print axioms Kemeny.outside_bound
#print axioms Kemeny.supported_nonempty
#print axioms Kemeny.balance
#print axioms Kemeny.redirect_sum
#print axioms Kemeny.select_tour

-- Bypass
#print axioms Kemeny.bypass_ne
#print axioms Kemeny.bypass_roots
#print axioms Kemeny.fin_tour

-- Reach
#print axioms Kemeny.hits_iff_iterate
#print axioms Kemeny.tour_iff_iterate

-- Domain
#print axioms Kemeny.support_iterate
#print axioms Kemeny.tour_irreducible
#print axioms Kemeny.select_tree
#print axioms Kemeny.oneMass_pos_iff
#print axioms Kemeny.Irreducible.oneMass_pos

-- Endpoint
#print axioms Kemeny.change_leaf
#print axioms Kemeny.twin_roots
#print axioms Kemeny.single_missing
#print axioms Kemeny.twins_endpoint
#print axioms Kemeny.endpoint

-- EndpointSupport
#print axioms Kemeny.endpoint_saturation
#print axioms Kemeny.positive_change
#print axioms Kemeny.root_erase_iff
#print axioms Kemeny.missing_avoided
#print axioms Kemeny.same_missing
#print axioms Kemeny.switch_missing
#print axioms Kemeny.OneShort.no_chord
#print axioms Kemeny.OneShort.rejoin

-- EndpointClass
#print axioms Kemeny.positive_tree
#print axioms Kemeny.OneShort.no_loop
#print axioms Kemeny.OneShort.branches
#print axioms Kemeny.splice_tour
#print axioms Kemeny.twins_of_branches
#print axioms Kemeny.endpoint_iff

-- OnlyBypass
#print axioms Kemeny.change_only_bypass

-- Odds
#print axioms Kemeny.redirect_cost
#print axioms Kemeny.redirect_min
#print axioms Kemeny.redirect_eq
#print axioms Kemeny.wt_change
#print axioms Kemeny.baseline
#print axioms Kemeny.bill_lower
#print axioms Kemeny.bill_upper
#print axioms Kemeny.odds_stability

-- Saturation
#print axioms Kemeny.tight_lower
#print axioms Kemeny.tight_balance
#print axioms Kemeny.tight_bill
#print axioms Kemeny.tight_steps
#print axioms Kemeny.tight_coverage

-- TwoBypass
#print axioms Kemeny.no_three_return
#print axioms Kemeny.tour_square_unique
#print axioms Kemeny.double_bypass_root
#print axioms Kemeny.double_bypass_nonempty
#print axioms Kemeny.double_bypass_not_single

-- Sharp
#print axioms Kemeny.bypass_law
#print axioms Kemeny.bypass_wt
#print axioms Kemeny.bypass_mean
#print axioms Kemeny.bypass_oneMass
#print axioms Kemeny.bypass_twoMass
#print axioms Kemeny.bypass_excess
#print axioms Kemeny.bypass_unique
#print axioms Kemeny.bypass_error

-- Rigidity
#print axioms Kemeny.tight_unique
#print axioms Kemeny.pairs_pos_two
#print axioms Kemeny.tight_single
#print axioms Kemeny.entry_le
#print axioms Kemeny.unit_row
#print axioms Kemeny.as_bypass
#print axioms Kemeny.tight_form_unique

-- Radius
#print axioms Kemeny.price_pos
#print axioms Kemeny.radius_range
#print axioms Kemeny.error_iff
#print axioms Kemeny.error_ge_iff
#print axioms Kemeny.row_le_odds
#print axioms Kemeny.simultaneous
#print axioms Kemeny.minimum_only
#print axioms Kemeny.worst_tight
#print axioms Kemeny.row_rigid
#print axioms Kemeny.worst_form
#print axioms Kemeny.radius_inverse
#print axioms Kemeny.worst_iff

-- BypassTight
#print axioms Kemeny.bypass_tight

-- Forest
#print axioms Kemeny.hits_promote
#print axioms Kemeny.det_promote
#print axioms Kemeny.det_closed_complement
#print axioms Kemeny.det_jump
#print axioms Kemeny.cut_det

-- ForestPoly
#print axioms Kemeny.forest_expansion
#print axioms Kemeny.forest_coeff
#print axioms Kemeny.forest_one
#print axioms Kemeny.pairs_pointed
#print axioms Kemeny.forest_two

-- KemenyRatio
#print axioms Kemeny.one_mass_coeff
#print axioms Kemeny.two_mass_coeff
#print axioms Kemeny.excess_eq

-- Profile
#print axioms Kemeny.tight_iff
#print axioms Kemeny.bypass_irreducible
#print axioms Kemeny.inverse_profile
#print axioms Kemeny.sharp_profile
#print axioms Kemeny.majority_tour
#print axioms Kemeny.majority_boundary

-- Weighted
#print axioms Kemeny.weighted_stability
#print axioms Kemeny.refined_stability

-- Envelope
#print axioms Kemeny.rowTV_eq
#print axioms Kemeny.stability
#print axioms Kemeny.minimax_tv
#print axioms Kemeny.minimax_odds

-- ForestTrace
#print axioms Kemeny.det_shift
#print axioms Kemeny.shift_zero
#print axioms Kemeny.shift_one
#print axioms Kemeny.det_reset
#print axioms Kemeny.shift_pinned
#print axioms Kemeny.pinned_det
#print axioms Kemeny.constant_trace

-- ForestPassage
#print axioms Kemeny.superharmonic_constant
#print axioms Kemeny.inverse_rows
#print axioms Kemeny.exists_stationary
#print axioms Kemeny.stationary_inverse
#print axioms Kemeny.stationary_unique
#print axioms Kemeny.meanTimes_passage
#print axioms Kemeny.tree_det_pos
#print axioms Kemeny.passage_unique
#print axioms Kemeny.passage_average

-- ForestSurvival
#print axioms Kemeny.passage_nonneg
#print axioms Kemeny.survival_diag
#print axioms Kemeny.survival_bounds
#print axioms Kemeny.truncated_le
#print axioms Kemeny.survival_summable
#print axioms Kemeny.survival_passage
#print axioms Kemeny.survival_hasSum
#print axioms Kemeny.random_target

-- Triangle
#print axioms Kemeny.triangle_law
#print axioms Kemeny.tour_three
#print axioms Kemeny.triangle_support
#print axioms Kemeny.triangle_masses
#print axioms Kemeny.triangle_sharp

-- TriangleClass
#print axioms Kemeny.triangle_totals
#print axioms Kemeny.triangle_balanced
#print axioms Kemeny.triangle_equal
#print axioms Kemeny.triangle_iff

-- TriangleThreshold
#print axioms Kemeny.triangle_row
#print axioms Kemeny.triangle_threshold
#print axioms Kemeny.triangle_range

-- Main
#print axioms Kemeny.random_target_stability
