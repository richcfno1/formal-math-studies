import Main

#print Reserve.amt
#print Reserve.low
#print Reserve.deficit
#print Reserve.candidate
#print Reserve.cuts
#print Reserve.level
#print Reserve.Under
#print Reserve.Profile
#print Reserve.quota
#print Reserve.total
#print Reserve.tail
#print Reserve.height
#print Reserve.Job
#print Reserve.Valid
#print Reserve.Rule
#print Reserve.residual
#print Reserve.Allocation
#print Reserve.Feasible
#print Reserve.pressure
#print Reserve.draw
#print Reserve.cut
#print Reserve.takeWork
#print Reserve.state
#print Reserve.water
#print Reserve.Floor
#print Reserve.Witnesses
#print Reserve.envelope
#print Reserve.Ladder
#print Reserve.packOne
#print Reserve.Sealed
#print Reserve.Lottery
#print Reserve.mean
#print Reserve.certain
#print Reserve.average
#print Reserve.expected
#print Reserve.balance
#print Reserve.recover
#print Reserve.width
#print Reserve.excess
#print Reserve.harmonicCost
#print Reserve.penalty
#print Reserve.defect
#print Reserve.perMachine
#print Reserve.Safe
#print Reserve.Design
#print Reserve.clamp
#print Reserve.Certificate
#print Reserve.Guarantee
#print Reserve.mix
#print Reserve.slack
#print Reserve.bonus
#print Reserve.unitLoad
#print Reserve.uneven
#print Reserve.triple
#print Reserve.trial
#print Reserve.flat
#print Reserve.baseline

#check Reserve.mem_low
#check Reserve.amt_insert
#check Reserve.amt_erase
#check Reserve.deficit_bound
#check Reserve.deficit_at
#check Reserve.deficit_eq
#check Reserve.deficit_mono
#check Reserve.mem_cuts
#check Reserve.cuts_nonempty
#check Reserve.level_witness
#check Reserve.denominator
#check Reserve.level_bound
#check Reserve.supporting_cut
#check Reserve.level_support
#check Reserve.level_eq
#check Reserve.low_count
#check Reserve.quota_succ
#check Reserve.tail_top
#check Reserve.tail_step
#check Reserve.tail_under
#check Reserve.post_under
#check Reserve.height_eq
#check Reserve.height_count
#check Reserve.tail_zero
#check Reserve.cut_bound
#check Reserve.cut_tight
#check Reserve.smaller_height
#check Reserve.valid_inside
#check Reserve.step_amt
#check Reserve.residual_step
#check Reserve.residual_bound
#check Reserve.allocated
#check Reserve.allocated_pressure
#check Reserve.full_pressure
#check Reserve.pressure_bound
#check Reserve.total_bound
#check Reserve.draw_pos
#check Reserve.cut_exists
#check Reserve.work_valid
#check Reserve.state_eq
#check Reserve.state_step
#check Reserve.state_cap
#check Reserve.charge
#check Reserve.no_charge
#check Reserve.deficit_charge
#check Reserve.floor_of_charge
#check Reserve.water_floor
#check Reserve.envelope_piece
#check Reserve.envelope_attained
#check Reserve.floor_deficit
#check Reserve.witnesses_deficit
#check Reserve.universal_upper
#check Reserve.quota_split
#check Reserve.ladder_length
#check Reserve.ladder_mass
#check Reserve.packOne_valid
#check Reserve.quota_drop
#check Reserve.ladder_allocation
#check Reserve.ladder_feasible
#check Reserve.active_bound
#check Reserve.delete_bound
#check Reserve.sealed_delete
#check Reserve.adversary_from
#check Reserve.adversary
#check Reserve.water_exact
#check Reserve.mean_const
#check Reserve.mean_mono
#check Reserve.mean_sub
#check Reserve.mean_amount
#check Reserve.average_residual
#check Reserve.average_amt
#check Reserve.expected_certain
#check Reserve.deficit_jensen
#check Reserve.all_thresholds
#check Reserve.minimax_iff
#check Reserve.deficit_step
#check Reserve.deficit_slope
#check Reserve.spacing
#check Reserve.height_mono
#check Reserve.spacing_lower
#check Reserve.height_order
#check Reserve.tail_sum
#check Reserve.piece_sum
#check Reserve.pieces_before
#check Reserve.pieces_after
#check Reserve.exposed
#check Reserve.expose_tail
#check Reserve.envelope_order
#check Reserve.level_iff
#check Reserve.same_envelope
#check Reserve.height_balance
#check Reserve.pre_balance
#check Reserve.inverse_knots
#check Reserve.identify_profile
#check Reserve.identify_reserves
#check Reserve.hinge_sum
#check Reserve.width_nonneg
#check Reserve.excess_nonneg
#check Reserve.propagation
#check Reserve.passage
#check Reserve.compare_tails
#check Reserve.equal_tail_iff
#check Reserve.dominance
#check Reserve.same_deficits_iff
#check Reserve.deficit_nonneg
#check Reserve.deficit_zero
#check Reserve.penalty_nonneg
#check Reserve.defect_nonneg
#check Reserve.per_step
#check Reserve.telescope
#check Reserve.exact_defect
#check Reserve.defect_zero
#check Reserve.top_level
#check Reserve.first_cut
#check Reserve.singleton_guarantee
#check Reserve.singleton_attack
#check Reserve.safe_iff
#check Reserve.mean_safe_iff
#check Reserve.capacity_price
#check Reserve.budget_bound
#check Reserve.critical_design
#check Reserve.equal_design
#check Reserve.clamp_exists
#check Reserve.below_clamp
#check Reserve.above_clamp
#check Reserve.deficit_total
#check Reserve.clamp_le
#check Reserve.clamp_best
#check Reserve.below_equal
#check Reserve.above_equal
#check Reserve.clamp_interchangeable
#check Reserve.two_knot_test
#check Reserve.exact_certificate
#check Reserve.certificate_bound
#check Reserve.guarantee_iff
#check Reserve.polyhedral
#check Reserve.simultaneous
#check Reserve.shift_tail
#check Reserve.tail_order
#check Reserve.error_bound
#check Reserve.mix_profile
#check Reserve.mix_sum
#check Reserve.mix_quota
#check Reserve.slack_nonneg
#check Reserve.active_subset
#check Reserve.balance_bonus
#check Reserve.full_bonus
#check Reserve.concavity
#check Reserve.interpolation_iff
#check Reserve.count_from_sample
#check Reserve.sampled_iff
#check Reserve.silent_profile
#check Reserve.silent
#check Reserve.unit_profile
#check Reserve.bool_univ
#check Reserve.missing_counts
#check Reserve.pair_budget
#check Reserve.triple_all
#check Reserve.triple_knots
#check Reserve.worst_machine_tie
#check Reserve.flat_profile
#check Reserve.flat_quota
#check Reserve.three_card
#check Reserve.triple_sum
#check Reserve.triple_nonneg
#check Reserve.triple_pair
#check Reserve.triple_top
#check Reserve.second_formula
#check Reserve.first_formula
#check Reserve.four_pieces
#check Reserve.flat_trace
#check Reserve.separating_intensity
#check Reserve.blind_interval
#check Reserve.minimax
#check Reserve.provision
#check Reserve.overload_budget
#check Reserve.indistinguishable

#print axioms Reserve.mem_low
#print axioms Reserve.amt_insert
#print axioms Reserve.amt_erase
#print axioms Reserve.deficit_bound
#print axioms Reserve.deficit_at
#print axioms Reserve.deficit_eq
#print axioms Reserve.deficit_mono
#print axioms Reserve.mem_cuts
#print axioms Reserve.cuts_nonempty
#print axioms Reserve.level_witness
#print axioms Reserve.denominator
#print axioms Reserve.level_bound
#print axioms Reserve.supporting_cut
#print axioms Reserve.level_support
#print axioms Reserve.level_eq
#print axioms Reserve.low_count
#print axioms Reserve.quota_succ
#print axioms Reserve.tail_top
#print axioms Reserve.tail_step
#print axioms Reserve.tail_under
#print axioms Reserve.post_under
#print axioms Reserve.height_eq
#print axioms Reserve.height_count
#print axioms Reserve.tail_zero
#print axioms Reserve.cut_bound
#print axioms Reserve.cut_tight
#print axioms Reserve.smaller_height
#print axioms Reserve.valid_inside
#print axioms Reserve.step_amt
#print axioms Reserve.residual_step
#print axioms Reserve.residual_bound
#print axioms Reserve.allocated
#print axioms Reserve.allocated_pressure
#print axioms Reserve.full_pressure
#print axioms Reserve.pressure_bound
#print axioms Reserve.total_bound
#print axioms Reserve.draw_pos
#print axioms Reserve.cut_exists
#print axioms Reserve.work_valid
#print axioms Reserve.state_eq
#print axioms Reserve.state_step
#print axioms Reserve.state_cap
#print axioms Reserve.charge
#print axioms Reserve.no_charge
#print axioms Reserve.deficit_charge
#print axioms Reserve.floor_of_charge
#print axioms Reserve.water_floor
#print axioms Reserve.envelope_piece
#print axioms Reserve.envelope_attained
#print axioms Reserve.floor_deficit
#print axioms Reserve.witnesses_deficit
#print axioms Reserve.universal_upper
#print axioms Reserve.quota_split
#print axioms Reserve.ladder_length
#print axioms Reserve.ladder_mass
#print axioms Reserve.packOne_valid
#print axioms Reserve.quota_drop
#print axioms Reserve.ladder_allocation
#print axioms Reserve.ladder_feasible
#print axioms Reserve.active_bound
#print axioms Reserve.delete_bound
#print axioms Reserve.sealed_delete
#print axioms Reserve.adversary_from
#print axioms Reserve.adversary
#print axioms Reserve.water_exact
#print axioms Reserve.mean_const
#print axioms Reserve.mean_mono
#print axioms Reserve.mean_sub
#print axioms Reserve.mean_amount
#print axioms Reserve.average_residual
#print axioms Reserve.average_amt
#print axioms Reserve.expected_certain
#print axioms Reserve.deficit_jensen
#print axioms Reserve.all_thresholds
#print axioms Reserve.minimax_iff
#print axioms Reserve.deficit_step
#print axioms Reserve.deficit_slope
#print axioms Reserve.spacing
#print axioms Reserve.height_mono
#print axioms Reserve.spacing_lower
#print axioms Reserve.height_order
#print axioms Reserve.tail_sum
#print axioms Reserve.piece_sum
#print axioms Reserve.pieces_before
#print axioms Reserve.pieces_after
#print axioms Reserve.exposed
#print axioms Reserve.expose_tail
#print axioms Reserve.envelope_order
#print axioms Reserve.level_iff
#print axioms Reserve.same_envelope
#print axioms Reserve.height_balance
#print axioms Reserve.pre_balance
#print axioms Reserve.inverse_knots
#print axioms Reserve.identify_profile
#print axioms Reserve.identify_reserves
#print axioms Reserve.hinge_sum
#print axioms Reserve.width_nonneg
#print axioms Reserve.excess_nonneg
#print axioms Reserve.propagation
#print axioms Reserve.passage
#print axioms Reserve.compare_tails
#print axioms Reserve.equal_tail_iff
#print axioms Reserve.dominance
#print axioms Reserve.same_deficits_iff
#print axioms Reserve.deficit_nonneg
#print axioms Reserve.deficit_zero
#print axioms Reserve.penalty_nonneg
#print axioms Reserve.defect_nonneg
#print axioms Reserve.per_step
#print axioms Reserve.telescope
#print axioms Reserve.exact_defect
#print axioms Reserve.defect_zero
#print axioms Reserve.top_level
#print axioms Reserve.first_cut
#print axioms Reserve.singleton_guarantee
#print axioms Reserve.singleton_attack
#print axioms Reserve.safe_iff
#print axioms Reserve.mean_safe_iff
#print axioms Reserve.capacity_price
#print axioms Reserve.budget_bound
#print axioms Reserve.critical_design
#print axioms Reserve.equal_design
#print axioms Reserve.clamp_exists
#print axioms Reserve.below_clamp
#print axioms Reserve.above_clamp
#print axioms Reserve.deficit_total
#print axioms Reserve.clamp_le
#print axioms Reserve.clamp_best
#print axioms Reserve.below_equal
#print axioms Reserve.above_equal
#print axioms Reserve.clamp_interchangeable
#print axioms Reserve.two_knot_test
#print axioms Reserve.exact_certificate
#print axioms Reserve.certificate_bound
#print axioms Reserve.guarantee_iff
#print axioms Reserve.polyhedral
#print axioms Reserve.simultaneous
#print axioms Reserve.shift_tail
#print axioms Reserve.tail_order
#print axioms Reserve.error_bound
#print axioms Reserve.mix_profile
#print axioms Reserve.mix_sum
#print axioms Reserve.mix_quota
#print axioms Reserve.slack_nonneg
#print axioms Reserve.active_subset
#print axioms Reserve.balance_bonus
#print axioms Reserve.full_bonus
#print axioms Reserve.concavity
#print axioms Reserve.interpolation_iff
#print axioms Reserve.count_from_sample
#print axioms Reserve.sampled_iff
#print axioms Reserve.silent_profile
#print axioms Reserve.silent
#print axioms Reserve.unit_profile
#print axioms Reserve.bool_univ
#print axioms Reserve.missing_counts
#print axioms Reserve.pair_budget
#print axioms Reserve.triple_all
#print axioms Reserve.triple_knots
#print axioms Reserve.worst_machine_tie
#print axioms Reserve.flat_profile
#print axioms Reserve.flat_quota
#print axioms Reserve.three_card
#print axioms Reserve.triple_sum
#print axioms Reserve.triple_nonneg
#print axioms Reserve.triple_pair
#print axioms Reserve.triple_top
#print axioms Reserve.second_formula
#print axioms Reserve.first_formula
#print axioms Reserve.four_pieces
#print axioms Reserve.flat_trace
#print axioms Reserve.separating_intensity
#print axioms Reserve.blind_interval
#print axioms Reserve.minimax
#print axioms Reserve.provision
#print axioms Reserve.overload_budget
#print axioms Reserve.indistinguishable
