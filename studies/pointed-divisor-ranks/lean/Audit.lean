import Main

/- Definitions and proof dependencies for the entire study. -/

#print Bundle.Prices
#print Bundle.forgetPrice
#print Bundle.peaks
#print Bundle.defect
#print Bundle.Patterns
#print Bundle.Winners
#print Bundle.patternPrice
#print Bundle.winnerEquiv
#print Bundle.specialCount
#print Bundle.surplus
#print Bundle.degree
#print Bundle.Effective
#print Bundle.Equivalent
#print Bundle.Covers
#print Bundle.RankGE
#print Bundle.Gonality
#print Bundle.quot
#print Bundle.price
#print Bundle.quota
#print Bundle.demand
#print Bundle.FreeRank
#print Bundle.frequency
#print Bundle.minimumCount
#print Bundle.fee
#print Bundle.bill
#print Bundle.unitAt
#print Bundle.correction
#print Bundle.SameSamples
#print Bundle.Resolves
#print Bundle.Fits
#print Bundle.areas
#print Bundle.gain
#print Bundle.bound
#print Bundle.transition
#print Bundle.valency
#print Bundle.canonical
#print Bundle.scores
#print Bundle.rankValue
#print Bundle.Weak
#print Bundle.weakEquiv
#print Bundle.weakFinite
#print Bundle.shortfall
#print Bundle.Score
#print Bundle.lap
#print Bundle.send
#print Bundle.twist
#print Bundle.activeCount

#check Bundle.tree_lap
#check Bundle.lap_tree
#check Bundle.rank_exact
#check Bundle.equivalent_iff
#check Bundle.packet_rank
#check Bundle.packet_duality
#check Bundle.tree_rank
#check Bundle.rankValue_iff
#check Bundle.degree_gap
#check Bundle.universal_lower
#check Bundle.tree_gonality
#check Bundle.equality_iff
#check Bundle.constant_unique
#check Bundle.sharp_prices
#check Bundle.winnerEquiv
#check Bundle.count_special
#check Bundle.count_tail
#check Bundle.minimum_and_count
#check Bundle.counts_order
#check Bundle.transpose_sequence
#check Bundle.rank_two_separation
#check Bundle.score_reflection_general
#check Bundle.reflection_iff_tree
#check Bundle.riemann_roch
#check Bundle.peak_reflection
#check Bundle.invert_score
#check Bundle.scores_histogram
#check Bundle.pointed_data
#check Bundle.sample_complete
#check Bundle.missed_pair
#check Bundle.resolving_iff
#check Bundle.square_example
#check Bundle.large_example
#check Bundle.transition_example

#print axioms Bundle.equivalent_iff
#print axioms Bundle.rank_equiv
#print axioms Bundle.prices_range
#print axioms Bundle.prices_ext
#print axioms Bundle.forget_bijective
#print axioms Bundle.price_count
#print axioms Bundle.mem_peaks
#print axioms Bundle.pattern_data
#print axioms Bundle.pattern_degree
#print axioms Bundle.pattern_injective
#print axioms Bundle.classify
#print axioms Bundle.count_special
#print axioms Bundle.count_tail
#print axioms Bundle.split_price
#print axioms Bundle.surplus_zero
#print axioms Bundle.degree_gap
#print axioms Bundle.score_top
#print axioms Bundle.score_area
#print axioms Bundle.free_lower
#print axioms Bundle.universal_lower
#print axioms Bundle.sharp_prices
#print axioms Bundle.put_price
#print axioms Bundle.realize
#print axioms Bundle.attain
#print axioms Bundle.tree_gonality
#print axioms Bundle.degree_sub
#print axioms Bundle.degree_add
#print axioms Bundle.decompose
#print axioms Bundle.price_range
#print axioms Bundle.degree_eq
#print axioms Bundle.demand_nonneg
#print axioms Bundle.demand_le
#print axioms Bundle.fee_le_iff
#print axioms Bundle.covers_iff
#print axioms Bundle.demand_lt
#print axioms Bundle.free_of_rank
#print axioms Bundle.degree_unit
#print axioms Bundle.unit_eff
#print axioms Bundle.degree_scale
#print axioms Bundle.rank_exact
#print axioms Bundle.rank_of_free
#print axioms Bundle.frequency_sum
#print axioms Bundle.score_curvature
#print axioms Bundle.score_one
#print axioms Bundle.score_extension
#print axioms Bundle.scores_histogram
#print axioms Bundle.permuted_degree
#print axioms Bundle.permuted_rank
#print axioms Bundle.minimum_and_count
#print axioms Bundle.transpose_sequence
#print axioms Bundle.rank_two_separation
#print axioms Bundle.square_example
#print axioms Bundle.large_example
#print axioms Bundle.transition_example
#print axioms Bundle.packet_selection
#print axioms Bundle.packet_duality
#print axioms Bundle.unit_sum
#print axioms Bundle.unit_remove_nonneg
#print axioms Bundle.bill_remove
#print axioms Bundle.bill_remove_lt
#print axioms Bundle.bill_insert_empty
#print axioms Bundle.pivot
#print axioms Bundle.score_update
#print axioms Bundle.step_cost
#print axioms Bundle.step_separates
#print axioms Bundle.negative_rank
#print axioms Bundle.high_rank
#print axioms Bundle.score_rank_congr
#print axioms Bundle.offset_scores
#print axioms Bundle.pointed_data
#print axioms Bundle.sample_complete
#print axioms Bundle.resolving_upper
#print axioms Bundle.missed_pair
#print axioms Bundle.resolving_iff
#print axioms Bundle.gain_nonneg
#print axioms Bundle.le_gain
#print axioms Bundle.gain_spec
#print axioms Bundle.gain_swap_le
#print axioms Bundle.gain_symm
#print axioms Bundle.bound_symm
#print axioms Bundle.gain_pos_iff
#print axioms Bundle.small_defect
#print axioms Bundle.transition_iff
#print axioms Bundle.degree_valency
#print axioms Bundle.price_of_repr
#print axioms Bundle.score_repr
#print axioms Bundle.score_reflection_general
#print axioms Bundle.score_reflection
#print axioms Bundle.reflection_iff_tree
#print axioms Bundle.score_zero
#print axioms Bundle.rankValue_min
#print axioms Bundle.score_le_rankValue
#print axioms Bundle.rankValue_spec
#print axioms Bundle.rankValue_iff
#print axioms Bundle.riemann_roch
#print axioms Bundle.peak_reflection
#print axioms Bundle.packet_exact
#print axioms Bundle.constant_rank
#print axioms Bundle.bill_zero
#print axioms Bundle.price_of_quota_one
#print axioms Bundle.degree_of_quota_one
#print axioms Bundle.demand_shift
#print axioms Bundle.critical_packet
#print axioms Bundle.tree_of_quota
#print axioms Bundle.rigid_minimum
#print axioms Bundle.non_tree_minimum
#print axioms Bundle.equality_iff
#print axioms Bundle.constant_unique
#print axioms Bundle.weak_count
#print axioms Bundle.demand_bill
#print axioms Bundle.buy
#print axioms Bundle.packet_rank
#print axioms Bundle.free_packets
#print axioms Bundle.quota_pos
#print axioms Bundle.fee_bound
#print axioms Bundle.weak_duality
#print axioms Bundle.free_of_score
#print axioms Bundle.threshold
#print axioms Bundle.tree_rank
#print axioms Bundle.swap_peak
#print axioms Bundle.transpose_count
#print axioms Bundle.more_labels
#print axioms Bundle.counts_order
#print axioms Bundle.rank_two_candidates
#print axioms Bundle.rank_two_gain
#print axioms Bundle.rank_two_peaks
#print axioms Bundle.rank_two_counts
#print axioms Bundle.lap_sum
#print axioms Bundle.lap_add
#print axioms Bundle.lap_sub
#print axioms Bundle.lap_scale
#print axioms Bundle.lap_edge
#print axioms Bundle.bridge_send
#print axioms Bundle.walk_send
#print axioms Bundle.lap_sum_fun
#print axioms Bundle.lap_of_swaps
#print axioms Bundle.tree_lap
#print axioms Bundle.lap_energy
#print axioms Bundle.eq_of_energy_nonpos
#print axioms Bundle.lap_send_dot
#print axioms Bundle.bridge_of_send
#print axioms Bundle.lap_tree
#print axioms Bundle.twist_add
#print axioms Bundle.degree_twist
#print axioms Bundle.price_twist
#print axioms Bundle.quota_twist
#print axioms Bundle.score_twist
#print axioms Bundle.active_bounds
#print axioms Bundle.shortfall_support
#print axioms Bundle.quota_bounds
#print axioms Bundle.support_twist
#print axioms Bundle.invert_score
#print axioms Bundle.score_le_of_samples
#print axioms Bundle.scores_of_samples
#print axioms Bundle.Prices
#print axioms Bundle.forgetPrice
#print axioms Bundle.peaks
#print axioms Bundle.defect
#print axioms Bundle.Patterns
#print axioms Bundle.Winners
#print axioms Bundle.patternPrice
#print axioms Bundle.winnerEquiv
#print axioms Bundle.specialCount
#print axioms Bundle.surplus
#print axioms Bundle.degree
#print axioms Bundle.Effective
#print axioms Bundle.Equivalent
#print axioms Bundle.Covers
#print axioms Bundle.RankGE
#print axioms Bundle.Gonality
#print axioms Bundle.quot
#print axioms Bundle.price
#print axioms Bundle.quota
#print axioms Bundle.demand
#print axioms Bundle.FreeRank
#print axioms Bundle.frequency
#print axioms Bundle.minimumCount
#print axioms Bundle.fee
#print axioms Bundle.bill
#print axioms Bundle.unitAt
#print axioms Bundle.correction
#print axioms Bundle.SameSamples
#print axioms Bundle.Resolves
#print axioms Bundle.Fits
#print axioms Bundle.areas
#print axioms Bundle.gain
#print axioms Bundle.bound
#print axioms Bundle.transition
#print axioms Bundle.valency
#print axioms Bundle.canonical
#print axioms Bundle.scores
#print axioms Bundle.rankValue
#print axioms Bundle.Weak
#print axioms Bundle.weakEquiv
#print axioms Bundle.weakFinite
#print axioms Bundle.shortfall
#print axioms Bundle.Score
#print axioms Bundle.lap
#print axioms Bundle.send
#print axioms Bundle.twist
#print axioms Bundle.activeCount
