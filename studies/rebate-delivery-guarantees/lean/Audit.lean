import Main

/-! Definitions, theorem signatures and axiom inventory for every named declaration. -/

#print Rebate.Bids
#print Rebate.Rule
#print Rebate.Ranked
#print Rebate.eraseBid
#print Rebate.issue
#print Rebate.amount
#print Rebate.Survives
#print Rebate.Secure
#print Rebate.step
#print Rebate.block
#print Rebate.total
#print Rebate.firstPaid
#print Rebate.Readout
#print Rebate.price
#print Rebate.extend
#print Rebate.blockAmount
#print Rebate.Stage
#print Rebate.Schedule
#print Rebate.Weak
#print Rebate.Row
#print Rebate.Row.Holds
#print Rebate.Row.Positive
#print Rebate.boundRow
#print Rebate.move
#print Rebate.rows
#print Rebate.Good
#print Rebate.Row.denom
#print Rebate.Row.ceiling
#print Rebate.candidates
#print Rebate.baseline
#print Rebate.optimum
#print Rebate.Labels
#print Rebate.NamedRule
#print Rebate.label
#print Rebate.pay
#print Rebate.Named
#print Rebate.exchange
#print Rebate.average
#print Rebate.pooled
#print Rebate.losers
#print Rebate.shortValue
#print Rebate.utility

#check Rebate.head_survives
#check Rebate.longer
#check Rebate.ranked_step
#check Rebate.erase_step
#check Rebate.issue_step
#check Rebate.sum_block
#check Rebate.sum_head
#check Rebate.spend_step
#check Rebate.receive_step
#check Rebate.layers
#check Rebate.extension_step
#check Rebate.extension_issue
#check Rebate.issue_layers
#check Rebate.amount_layers
#check Rebate.dormant
#check Rebate.stage_all
#check Rebate.extend_secure
#check Rebate.readout_nn
#check Rebate.readout_zero
#check Rebate.weak_readout
#check Rebate.Weak.later
#check Rebate.Weak.slack
#check Rebate.max_loss
#check Rebate.floor_paid
#check Rebate.move_positive
#check Rebate.rows_pos
#check Rebate.zero_good
#check Rebate.terminal
#check Rebate.active
#check Rebate.good_le
#check Rebate.move_iff
#check Rebate.remaining
#check Rebate.one_positive
#check Rebate.push
#check Rebate.pull
#check Rebate.head_short
#check Rebate.head_forces
#check Rebate.premium_bound
#check Rebate.weak_rows
#check Rebate.necessary
#check Rebate.flat
#check Rebate.high_stage
#check Rebate.low_stage
#check Rebate.same_stage
#check Rebate.produce
#check Rebate.sufficient
#check Rebate.row_iff
#check Rebate.baseline_iff
#check Rebate.baseline_nn
#check Rebate.attainable
#check Rebate.exact_iff
#check Rebate.survives_zero
#check Rebate.no_survival
#check Rebate.complete
#check Rebate.scarce
#check Rebate.baseline_pos
#check Rebate.positive_iff
#check Rebate.pure_row
#check Rebate.strict
#check Rebate.first_ceiling
#check Rebate.saturation
#check Rebate.label_injective
#check Rebate.named_of_secure
#check Rebate.exchange_twice
#check Rebate.exchange_label
#check Rebate.pay_swap
#check Rebate.avg_const
#check Rebate.avg_mono
#check Rebate.avg_pay
#check Rebate.avg_range
#check Rebate.pooled_nn
#check Rebate.pooled_budget
#check Rebate.pooled_paid
#check Rebate.pooled_zero
#check Rebate.pooled_weak
#check Rebate.named_iff
#check Rebate.cheapest
#check Rebate.squeeze
#check Rebate.winners_zero
#check Rebate.labeled_stability
#check Rebate.squeeze_exact
#check Rebate.delivery_rigidity
#check Rebate.short_feasible
#check Rebate.short_optimum
#check Rebate.five_bidders
#check Rebate.incentive
#check Rebate.rational

#print axioms Rebate.Bids
#print axioms Rebate.Rule
#print axioms Rebate.Ranked
#print axioms Rebate.eraseBid
#print axioms Rebate.issue
#print axioms Rebate.amount
#print axioms Rebate.Survives
#print axioms Rebate.Secure
#print axioms Rebate.step
#print axioms Rebate.block
#print axioms Rebate.total
#print axioms Rebate.firstPaid
#print axioms Rebate.Readout
#print axioms Rebate.price
#print axioms Rebate.extend
#print axioms Rebate.blockAmount
#print axioms Rebate.Stage
#print axioms Rebate.Schedule
#print axioms Rebate.Weak
#print axioms Rebate.Row
#print axioms Rebate.Row.Holds
#print axioms Rebate.Row.Positive
#print axioms Rebate.boundRow
#print axioms Rebate.move
#print axioms Rebate.rows
#print axioms Rebate.Good
#print axioms Rebate.Row.denom
#print axioms Rebate.Row.ceiling
#print axioms Rebate.candidates
#print axioms Rebate.baseline
#print axioms Rebate.optimum
#print axioms Rebate.Labels
#print axioms Rebate.NamedRule
#print axioms Rebate.label
#print axioms Rebate.pay
#print axioms Rebate.Named
#print axioms Rebate.exchange
#print axioms Rebate.average
#print axioms Rebate.pooled
#print axioms Rebate.losers
#print axioms Rebate.shortValue
#print axioms Rebate.utility
#print axioms Rebate.head_survives
#print axioms Rebate.longer
#print axioms Rebate.ranked_step
#print axioms Rebate.erase_step
#print axioms Rebate.issue_step
#print axioms Rebate.sum_block
#print axioms Rebate.sum_head
#print axioms Rebate.spend_step
#print axioms Rebate.receive_step
#print axioms Rebate.layers
#print axioms Rebate.extension_step
#print axioms Rebate.extension_issue
#print axioms Rebate.issue_layers
#print axioms Rebate.amount_layers
#print axioms Rebate.dormant
#print axioms Rebate.stage_all
#print axioms Rebate.extend_secure
#print axioms Rebate.readout_nn
#print axioms Rebate.readout_zero
#print axioms Rebate.weak_readout
#print axioms Rebate.Weak.later
#print axioms Rebate.Weak.slack
#print axioms Rebate.max_loss
#print axioms Rebate.floor_paid
#print axioms Rebate.move_positive
#print axioms Rebate.rows_pos
#print axioms Rebate.zero_good
#print axioms Rebate.terminal
#print axioms Rebate.active
#print axioms Rebate.good_le
#print axioms Rebate.move_iff
#print axioms Rebate.remaining
#print axioms Rebate.one_positive
#print axioms Rebate.push
#print axioms Rebate.pull
#print axioms Rebate.head_short
#print axioms Rebate.head_forces
#print axioms Rebate.premium_bound
#print axioms Rebate.weak_rows
#print axioms Rebate.necessary
#print axioms Rebate.flat
#print axioms Rebate.high_stage
#print axioms Rebate.low_stage
#print axioms Rebate.same_stage
#print axioms Rebate.produce
#print axioms Rebate.sufficient
#print axioms Rebate.row_iff
#print axioms Rebate.baseline_iff
#print axioms Rebate.baseline_nn
#print axioms Rebate.attainable
#print axioms Rebate.exact_iff
#print axioms Rebate.survives_zero
#print axioms Rebate.no_survival
#print axioms Rebate.complete
#print axioms Rebate.scarce
#print axioms Rebate.baseline_pos
#print axioms Rebate.positive_iff
#print axioms Rebate.pure_row
#print axioms Rebate.strict
#print axioms Rebate.first_ceiling
#print axioms Rebate.saturation
#print axioms Rebate.label_injective
#print axioms Rebate.named_of_secure
#print axioms Rebate.exchange_twice
#print axioms Rebate.exchange_label
#print axioms Rebate.pay_swap
#print axioms Rebate.avg_const
#print axioms Rebate.avg_mono
#print axioms Rebate.avg_pay
#print axioms Rebate.avg_range
#print axioms Rebate.pooled_nn
#print axioms Rebate.pooled_budget
#print axioms Rebate.pooled_paid
#print axioms Rebate.pooled_zero
#print axioms Rebate.pooled_weak
#print axioms Rebate.named_iff
#print axioms Rebate.cheapest
#print axioms Rebate.squeeze
#print axioms Rebate.winners_zero
#print axioms Rebate.labeled_stability
#print axioms Rebate.squeeze_exact
#print axioms Rebate.delivery_rigidity
#print axioms Rebate.short_feasible
#print axioms Rebate.short_optimum
#print axioms Rebate.five_bidders
#print axioms Rebate.incentive
#print axioms Rebate.rational
