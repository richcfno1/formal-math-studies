import Main

/-! Core definitions, statements and axiom dependencies. -/

#print Approval.Regular
#print Approval.points
#print Approval.harm
#print Approval.count
#print Approval.score
#print Approval.welfare
#print Approval.Winner
#print Approval.Efficient
#print Approval.replace
#print Approval.Stable
#print Approval.gain
#print Approval.charge
#print Approval.num
#print Approval.den
#print Approval.piece
#print Approval.profile
#print Approval.residual
#print Approval.ExactBallot
#print Approval.Shape
#print Approval.losses
#print Approval.slack
#print Approval.bloc
#print Approval.ratios
#print Approval.RationalShare
#print Approval.top
#print Approval.base
#print Approval.cutoff
#print Approval.Crossing
#print Approval.atMost
#print Approval.Extremal
#print Approval.fans
#print Approval.weight
#print Approval.mass
#print Approval.Canonical
#print Approval.represented
#print Approval.Partition.Place
#print Approval.Partition.Candidate
#print Approval.Partition.Voter
#print Approval.Partition.left
#print Approval.Partition.right
#print Approval.Partition.supporters
#print Approval.Partition.poll
#print Approval.Partition.rate
#print Approval.Unanimous
#print Approval.Five.left
#print Approval.Five.right
#print Approval.Five.better
#print Approval.Five.poll
#print Approval.Five.twice

#check Approval.Winner.stable
#check Approval.harm_regular
#check Approval.count_le
#check Approval.count_add
#check Approval.count_split
#check Approval.welfare_nonneg
#check Approval.gain_eq
#check Approval.sum_choice
#check Approval.ballot_charge
#check Approval.charge_balance
#check Approval.profile_attained
#check Approval.profile_le
#check Approval.Regular.le_one
#check Approval.den_pos
#check Approval.num_pos
#check Approval.profile_pos
#check Approval.profile_le_one
#check Approval.admissible
#check Approval.decompose
#check Approval.residual_parts
#check Approval.residual_nonneg
#check Approval.residual_zero
#check Approval.Shape.left
#check Approval.Shape.right
#check Approval.Shape.limits
#check Approval.accounting
#check Approval.slack_nonneg
#check Approval.loss_nonneg
#check Approval.stable_bound
#check Approval.loss_zero
#check Approval.equality_iff
#check Approval.approximate_bound
#check Approval.bloc_sum
#check Approval.bloc_score
#check Approval.bloc_welfare
#check Approval.committees
#check Approval.support_line
#check Approval.bloc_wins
#check Approval.bloc_efficient
#check Approval.realize
#check Approval.piece_attained
#check Approval.ratios_bound
#check Approval.slope_between
#check Approval.strict_contact
#check Approval.beat_bound
#check Approval.exact_profile
#check Approval.ratio_rational
#check Approval.contact_rational
#check Approval.attainment_iff
#check Approval.two_seats
#check Approval.base_pos
#check Approval.harmonic_piece
#check Approval.harmonic_attained
#check Approval.harmonic_exact
#check Approval.harmonic_nontrivial
#check Approval.cutoff_strict
#check Approval.step_test
#check Approval.crossing_min
#check Approval.minimizer_iff
#check Approval.adjacent
#check Approval.harmonic_value
#check Approval.unrestricted_contact
#check Approval.den_mono
#check Approval.distance_mono
#check Approval.within_distance
#check Approval.atMost_lower
#check Approval.distance_exact
#check Approval.pav_distance
#check Approval.pav_value
#check Approval.welfare_step
#check Approval.rounded_bound
#check Approval.pav_rounding
#check Approval.mem_fans
#check Approval.weight_pos
#check Approval.Extremal.test
#check Approval.Extremal.nonfan
#check Approval.Extremal.fan
#check Approval.Extremal.equal_mass
#check Approval.equal_set
#check Approval.Extremal.fans_nonempty
#check Approval.Extremal.private_exists
#check Approval.Extremal.mass_lower
#check Approval.Extremal.mass_identity
#check Approval.Extremal.voter_cap
#check Approval.Extremal.mass_upper
#check Approval.Extremal.population
#check Approval.Extremal.mass_one
#check Approval.Extremal.private_count
#check Approval.Extremal.column
#check Approval.Extremal.same_choices
#check Approval.Extremal.bloc_card
#check Approval.Extremal.common_fans
#check Approval.Extremal.canonical
#check Approval.welfare_columns
#check Approval.canonical_tight
#check Approval.minimal_iff
#check Approval.minimal_witness
#check Approval.sharp_size
#check Approval.Extremal.represented_mass
#check Approval.Extremal.min_weight
#check Approval.Extremal.mass_gap
#check Approval.Extremal.gap
#check Approval.Partition.mem_poll
#check Approval.Partition.columns
#check Approval.Partition.shape
#check Approval.Partition.row_group
#check Approval.Partition.row_private
#check Approval.Partition.uniform
#check Approval.Partition.total
#check Approval.Partition.winning
#check Approval.Partition.voter_count
#check Approval.Partition.totals
#check Approval.Partition.optimum
#check Approval.Partition.attained
#check Approval.Extremal.unanimous
#check Approval.Extremal.column_total
#check Approval.Extremal.weighted_count
#check Approval.Extremal.global_score
#check Approval.Extremal.nested
#check Approval.Extremal.order_columns
#check Approval.Extremal.global_welfare
#check Approval.Extremal.global
#check Approval.Five.scaled
#check Approval.Five.checks
#check Approval.Five.counterexample
#check Approval.thiele_profile
#check Approval.pav_profile
#check Approval.pav_remainder
#check Approval.five_seats

#print axioms Approval.Winner.stable
#print axioms Approval.harm_regular
#print axioms Approval.count_le
#print axioms Approval.count_add
#print axioms Approval.count_split
#print axioms Approval.welfare_nonneg
#print axioms Approval.gain_eq
#print axioms Approval.sum_choice
#print axioms Approval.ballot_charge
#print axioms Approval.charge_balance
#print axioms Approval.profile_attained
#print axioms Approval.profile_le
#print axioms Approval.Regular.le_one
#print axioms Approval.den_pos
#print axioms Approval.num_pos
#print axioms Approval.profile_pos
#print axioms Approval.profile_le_one
#print axioms Approval.admissible
#print axioms Approval.decompose
#print axioms Approval.residual_parts
#print axioms Approval.residual_nonneg
#print axioms Approval.residual_zero
#print axioms Approval.Shape.left
#print axioms Approval.Shape.right
#print axioms Approval.Shape.limits
#print axioms Approval.accounting
#print axioms Approval.slack_nonneg
#print axioms Approval.loss_nonneg
#print axioms Approval.stable_bound
#print axioms Approval.loss_zero
#print axioms Approval.equality_iff
#print axioms Approval.approximate_bound
#print axioms Approval.bloc_sum
#print axioms Approval.bloc_score
#print axioms Approval.bloc_welfare
#print axioms Approval.committees
#print axioms Approval.support_line
#print axioms Approval.bloc_wins
#print axioms Approval.bloc_efficient
#print axioms Approval.realize
#print axioms Approval.piece_attained
#print axioms Approval.ratios_bound
#print axioms Approval.slope_between
#print axioms Approval.strict_contact
#print axioms Approval.beat_bound
#print axioms Approval.exact_profile
#print axioms Approval.ratio_rational
#print axioms Approval.contact_rational
#print axioms Approval.attainment_iff
#print axioms Approval.two_seats
#print axioms Approval.base_pos
#print axioms Approval.harmonic_piece
#print axioms Approval.harmonic_attained
#print axioms Approval.harmonic_exact
#print axioms Approval.harmonic_nontrivial
#print axioms Approval.cutoff_strict
#print axioms Approval.step_test
#print axioms Approval.crossing_min
#print axioms Approval.minimizer_iff
#print axioms Approval.adjacent
#print axioms Approval.harmonic_value
#print axioms Approval.unrestricted_contact
#print axioms Approval.den_mono
#print axioms Approval.distance_mono
#print axioms Approval.within_distance
#print axioms Approval.atMost_lower
#print axioms Approval.distance_exact
#print axioms Approval.pav_distance
#print axioms Approval.pav_value
#print axioms Approval.welfare_step
#print axioms Approval.rounded_bound
#print axioms Approval.pav_rounding
#print axioms Approval.mem_fans
#print axioms Approval.weight_pos
#print axioms Approval.Extremal.test
#print axioms Approval.Extremal.nonfan
#print axioms Approval.Extremal.fan
#print axioms Approval.Extremal.equal_mass
#print axioms Approval.equal_set
#print axioms Approval.Extremal.fans_nonempty
#print axioms Approval.Extremal.private_exists
#print axioms Approval.Extremal.mass_lower
#print axioms Approval.Extremal.mass_identity
#print axioms Approval.Extremal.voter_cap
#print axioms Approval.Extremal.mass_upper
#print axioms Approval.Extremal.population
#print axioms Approval.Extremal.mass_one
#print axioms Approval.Extremal.private_count
#print axioms Approval.Extremal.column
#print axioms Approval.Extremal.same_choices
#print axioms Approval.Extremal.bloc_card
#print axioms Approval.Extremal.common_fans
#print axioms Approval.Extremal.canonical
#print axioms Approval.welfare_columns
#print axioms Approval.canonical_tight
#print axioms Approval.minimal_iff
#print axioms Approval.minimal_witness
#print axioms Approval.sharp_size
#print axioms Approval.Extremal.represented_mass
#print axioms Approval.Extremal.min_weight
#print axioms Approval.Extremal.mass_gap
#print axioms Approval.Extremal.gap
#print axioms Approval.Partition.mem_poll
#print axioms Approval.Partition.columns
#print axioms Approval.Partition.shape
#print axioms Approval.Partition.row_group
#print axioms Approval.Partition.row_private
#print axioms Approval.Partition.uniform
#print axioms Approval.Partition.total
#print axioms Approval.Partition.winning
#print axioms Approval.Partition.voter_count
#print axioms Approval.Partition.totals
#print axioms Approval.Partition.optimum
#print axioms Approval.Partition.attained
#print axioms Approval.Extremal.unanimous
#print axioms Approval.Extremal.column_total
#print axioms Approval.Extremal.weighted_count
#print axioms Approval.Extremal.global_score
#print axioms Approval.Extremal.nested
#print axioms Approval.Extremal.order_columns
#print axioms Approval.Extremal.global_welfare
#print axioms Approval.Extremal.global
#print axioms Approval.Five.scaled
#print axioms Approval.Five.checks
#print axioms Approval.Five.counterexample
#print axioms Approval.thiele_profile
#print axioms Approval.pav_profile
#print axioms Approval.pav_remainder
#print axioms Approval.five_seats
