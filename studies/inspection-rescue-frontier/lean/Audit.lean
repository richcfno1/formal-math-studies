import Main

/-! Core definitions, main statements and dependencies of every theorem. -/

#print Rescue.Law
#print Rescue.Prob
#print Rescue.atom
#print Rescue.Search
#print Rescue.hit
#print Rescue.Attack
#print Rescue.off
#print Rescue.tri
#print Rescue.Valid
#print Rescue.earlier
#print Rescue.last
#print Rescue.rank
#print Rescue.row
#print Rescue.count
#print Rescue.win
#print Rescue.rebate
#print Rescue.payoff
#print Rescue.m
#print Rescue.u
#print Rescue.value
#print Rescue.Guarantees
#print Rescue.Balanced
#print Rescue.Interior
#print Rescue.flags
#print Rescue.single
#print Rescue.double
#print Rescue.step
#print Rescue.base
#print Rescue.couple
#print Rescue.shift
#print Rescue.tol
#print Rescue.total
#print Rescue.uniform
#print Rescue.Front
#print Rescue.lead
#print Rescue.kick
#print Rescue.transport
#print Rescue.budget
#print Rescue.perturb
#print Rescue.Circulation
#print Rescue.First
#print Rescue.Table
#print Rescue.score
#print Rescue.average
#print Rescue.marginal
#print Rescue.Block
#print Rescue.Equalizes
#print Rescue.Anonymous
#print Rescue.loss
#print Rescue.Budget
#print Rescue.Small
#print Rescue.Admissible
#print Rescue.bias

#check Rescue.game_value
#check Rescue.searcher_iff
#check Rescue.hider_iff
#check Rescue.directions
#check Rescue.robust_floor
#check Rescue.triple_stability
#check Rescue.rank_stability
#check Rescue.bias_necessary
#check Rescue.bias_sufficient
#check Rescue.mass_stability
#check Rescue.equalizer_iff
#check Rescue.adversary_iff
#check Rescue.mean_win
#check Rescue.loss_identity
#check Rescue.payoff_formula
#check Rescue.base_sum
#check Rescue.base_attack
#check Rescue.shift_attack

-- Base
#print axioms Rescue.Prob.mono
#print axioms Rescue.expect_sum
#print axioms Rescue.expect_mul
#print axioms Rescue.Prob.const

-- Identities
#print axioms Rescue.Interior.large
#print axioms Rescue.Interior.positive
#print axioms Rescue.off_symm
#print axioms Rescue.off_sum
#print axioms Rescue.tri_swap
#print axioms Rescue.tri_eq
#print axioms Rescue.tri_sum
#print axioms Rescue.total_tri
#print axioms Rescue.last_swap
#print axioms Rescue.zero_case
#print axioms Rescue.compare_two
#print axioms Rescue.compare_three
#print axioms Rescue.rotate
#print axioms Rescue.rank_sum
#print axioms Rescue.row_sum

-- Moments
#print axioms Rescue.count_formula
#print axioms Rescue.payoff_formula
#print axioms Rescue.singleton_rebate
#print axioms Rescue.pair_rebate
#print axioms Rescue.factorial
#print axioms Rescue.flags_expectation
#print axioms Rescue.flags_pair
#print axioms Rescue.count_pair

-- Floor
#print axioms Rescue.count_bound
#print axioms Rescue.count_gap
#print axioms Rescue.rebate_nonneg
#print axioms Rescue.packing
#print axioms Rescue.expected_pairs
#print axioms Rescue.rebate_floor
#print axioms Rescue.robust_floor
#print axioms Rescue.sufficient

-- Baseline
#print axioms Rescue.weights
#print axioms Rescue.base_apply
#print axioms Rescue.singles_hit
#print axioms Rescue.doubles_hit
#print axioms Rescue.base_attack
#print axioms Rescue.base_pay
#print axioms Rescue.base_sum

-- Exchange
#print axioms Rescue.couple_hit
#print axioms Rescue.cost_bound
#print axioms Rescue.shift_attack
#print axioms Rescue.shift_pay
#print axioms Rescue.excess
#print axioms Rescue.within_row

-- Stability
#print axioms Rescue.cycle
#print axioms Rescue.across_rows
#print axioms Rescue.triple_stability
#print axioms Rescue.rows_stable
#print axioms Rescue.rank_stability
#print axioms Rescue.necessary

-- Uniform
#print axioms Rescue.total_pos
#print axioms Rescue.uniform_apply
#print axioms Rescue.uniform_prob
#print axioms Rescue.invariant
#print axioms Rescue.uniform_order
#print axioms Rescue.uniform_last
#print axioms Rescue.uniform_balanced

-- Front
#print axioms Rescue.front_exists
#print axioms Rescue.tail_equal
#print axioms Rescue.front_compare
#print axioms Rescue.front_last

-- Transport
#print axioms Rescue.lead_ok
#print axioms Rescue.kick_self
#print axioms Rescue.kick_pair
#print axioms Rescue.kick_triple
#print axioms Rescue.flow_pair
#print axioms Rescue.flow_triple
#print axioms Rescue.flow_const
#print axioms Rescue.flow_bound
#print axioms Rescue.perturb_prob
#print axioms Rescue.realization
#print axioms Rescue.perturb_balanced

-- Race
#print axioms Rescue.first_iff
#print axioms Rescue.win_first
#print axioms Rescue.win_later
#print axioms Rescue.score_first
#print axioms Rescue.win_sum
#print axioms Rescue.swap_iff
#print axioms Rescue.same_win
#print axioms Rescue.mean_win
#print axioms Rescue.mean_score

-- Blocks
#print axioms Rescue.number_order
#print axioms Rescue.sorting
#print axioms Rescue.block_exists
#print axioms Rescue.block_tail
#print axioms Rescue.block_change

-- Flat
#print axioms Rescue.equalizer
#print axioms Rescue.equalizer_iff
#print axioms Rescue.loss_exact
#print axioms Rescue.loss_identity
#print axioms Rescue.loss_test

-- Dual
#print axioms Rescue.marginal_eq
#print axioms Rescue.mean_row
#print axioms Rescue.admissible_budget
#print axioms Rescue.uniform_strict
#print axioms Rescue.adversary_iff

-- Support
#print axioms Rescue.forced_uniform
#print axioms Rescue.strict_loss
#print axioms Rescue.mass_stability

-- Main
#print axioms Rescue.game_value
#print axioms Rescue.searcher_iff
#print axioms Rescue.bias_necessary
#print axioms Rescue.bias_sufficient
#print axioms Rescue.directions
#print axioms Rescue.hider_iff
