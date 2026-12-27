import Main

/- Model, mathematical statements and dependencies. -/

#print Relay.Pool
#print Relay.credit
#print Relay.capacity
#print Relay.need
#print Relay.supply
#print Relay.Hall
#print Relay.Covers
#print Relay.gap
#print Relay.offsets
#print Relay.splitAt
#print Relay.Shares
#print Relay.Cut
#print Relay.Cuts
#print Relay.account
#print Relay.Fabric
#print Relay.Quota
#print Relay.Demand
#print Relay.Flow
#print Relay.Plan
#print Relay.forbidden
#print Relay.Admissible
#print Relay.sites
#print Relay.mass
#print Relay.target
#print Relay.budget
#print Relay.incident
#print Relay.load
#print Relay.delta
#print Relay.Routes
#print Relay.Routable
#print Relay.tone
#print Relay.spent
#print Relay.total
#print Relay.Safe
#print Relay.dispatch
#print Relay.normalize
#print Relay.portion
#print Relay.twoHop
#print Relay.Hose
#print Relay.uniform
#print Relay.totalMass
#print Relay.bulk
#print Relay.squares
#print Relay.room
#print Relay.excess
#print Relay.initial
#print Relay.part
#print Relay.visits
#print Relay.Universal
#print Relay.price
#print Relay.optimum
#print Relay.best
#print Relay.twins
#print Relay.burst
#print Relay.threshold

#check Relay.credit_sum
#check Relay.credit_bound
#check Relay.necessary
#check Relay.submodular
#check Relay.supermodular
#check Relay.after
#check Relay.split_nonneg
#check Relay.split_le
#check Relay.complement_split
#check Relay.residual_hall
#check Relay.distribution
#check Relay.account_cut
#check Relay.account_row
#check Relay.share_test
#check Relay.mem_sites
#check Relay.mass_pos
#check Relay.budget_nonneg
#check Relay.budget_sym
#check Relay.budget_diag
#check Relay.group_sum
#check Relay.duality
#check Relay.separation
#check Relay.local_bound
#check Relay.escape
#check Relay.demand_sum
#check Relay.spent_pos
#check Relay.covered
#check Relay.spent_eq
#check Relay.charge
#check Relay.charges
#check Relay.total_le
#check Relay.charge_shares
#check Relay.dispatched
#check Relay.allocation_bound
#check Relay.safe_plan
#check Relay.plan_of_cuts
#check Relay.fits
#check Relay.active_rate
#check Relay.on_link
#check Relay.utilization
#check Relay.outgoing
#check Relay.flow_balance
#check Relay.route
#check Relay.mem_initial
#check Relay.double
#check Relay.add_excess
#check Relay.exclude
#check Relay.include_rate
#check Relay.ordering
#check Relay.zero_bound
#check Relay.prefix_test
#check Relay.matrix_eq
#check Relay.part_total
#check Relay.saturated
#check Relay.tight_links
#check Relay.paid_out
#check Relay.no_transit
#check Relay.no_outsider
#check Relay.exact_cuts
#check Relay.universality
#check Relay.uniform_test
#check Relay.room_pos
#check Relay.initial_pos
#check Relay.price_nonneg
#check Relay.at_peak
#check Relay.optimum_nonneg
#check Relay.optimum_iff
#check Relay.peak_plan
#check Relay.mandatory
#check Relay.twins_demand
#check Relay.twins_mass
#check Relay.twins_room
#check Relay.active_need
#check Relay.full_need
#check Relay.active_prefix
#check Relay.prefix_den
#check Relay.active_price
#check Relay.full_slack
#check Relay.attained
#check Relay.unique_tight
#check Relay.binding
#check Relay.indispensable

#print axioms Relay.Pool
#print axioms Relay.credit
#print axioms Relay.capacity
#print axioms Relay.need
#print axioms Relay.supply
#print axioms Relay.Hall
#print axioms Relay.Covers
#print axioms Relay.gap
#print axioms Relay.offsets
#print axioms Relay.splitAt
#print axioms Relay.Shares
#print axioms Relay.Cut
#print axioms Relay.Cuts
#print axioms Relay.account
#print axioms Relay.Fabric
#print axioms Relay.Quota
#print axioms Relay.Demand
#print axioms Relay.Flow
#print axioms Relay.Plan
#print axioms Relay.forbidden
#print axioms Relay.Admissible
#print axioms Relay.sites
#print axioms Relay.mass
#print axioms Relay.target
#print axioms Relay.budget
#print axioms Relay.incident
#print axioms Relay.load
#print axioms Relay.delta
#print axioms Relay.Routes
#print axioms Relay.Routable
#print axioms Relay.tone
#print axioms Relay.spent
#print axioms Relay.total
#print axioms Relay.Safe
#print axioms Relay.dispatch
#print axioms Relay.normalize
#print axioms Relay.portion
#print axioms Relay.twoHop
#print axioms Relay.Hose
#print axioms Relay.uniform
#print axioms Relay.totalMass
#print axioms Relay.bulk
#print axioms Relay.squares
#print axioms Relay.room
#print axioms Relay.excess
#print axioms Relay.initial
#print axioms Relay.part
#print axioms Relay.visits
#print axioms Relay.Universal
#print axioms Relay.price
#print axioms Relay.optimum
#print axioms Relay.best
#print axioms Relay.twins
#print axioms Relay.burst
#print axioms Relay.threshold
#print axioms Relay.credit_sum
#print axioms Relay.credit_bound
#print axioms Relay.necessary
#print axioms Relay.submodular
#print axioms Relay.supermodular
#print axioms Relay.after
#print axioms Relay.split_nonneg
#print axioms Relay.split_le
#print axioms Relay.complement_split
#print axioms Relay.residual_hall
#print axioms Relay.distribution
#print axioms Relay.account_cut
#print axioms Relay.account_row
#print axioms Relay.share_test
#print axioms Relay.mem_sites
#print axioms Relay.mass_pos
#print axioms Relay.budget_nonneg
#print axioms Relay.budget_sym
#print axioms Relay.budget_diag
#print axioms Relay.group_sum
#print axioms Relay.duality
#print axioms Relay.separation
#print axioms Relay.local_bound
#print axioms Relay.escape
#print axioms Relay.demand_sum
#print axioms Relay.spent_pos
#print axioms Relay.covered
#print axioms Relay.spent_eq
#print axioms Relay.charge
#print axioms Relay.charges
#print axioms Relay.total_le
#print axioms Relay.charge_shares
#print axioms Relay.dispatched
#print axioms Relay.allocation_bound
#print axioms Relay.safe_plan
#print axioms Relay.plan_of_cuts
#print axioms Relay.fits
#print axioms Relay.active_rate
#print axioms Relay.on_link
#print axioms Relay.utilization
#print axioms Relay.outgoing
#print axioms Relay.flow_balance
#print axioms Relay.route
#print axioms Relay.mem_initial
#print axioms Relay.double
#print axioms Relay.add_excess
#print axioms Relay.exclude
#print axioms Relay.include_rate
#print axioms Relay.ordering
#print axioms Relay.zero_bound
#print axioms Relay.prefix_test
#print axioms Relay.matrix_eq
#print axioms Relay.part_total
#print axioms Relay.saturated
#print axioms Relay.tight_links
#print axioms Relay.paid_out
#print axioms Relay.no_transit
#print axioms Relay.no_outsider
#print axioms Relay.exact_cuts
#print axioms Relay.universality
#print axioms Relay.uniform_test
#print axioms Relay.room_pos
#print axioms Relay.initial_pos
#print axioms Relay.price_nonneg
#print axioms Relay.at_peak
#print axioms Relay.optimum_nonneg
#print axioms Relay.optimum_iff
#print axioms Relay.peak_plan
#print axioms Relay.mandatory
#print axioms Relay.twins_demand
#print axioms Relay.twins_mass
#print axioms Relay.twins_room
#print axioms Relay.active_need
#print axioms Relay.full_need
#print axioms Relay.active_prefix
#print axioms Relay.prefix_den
#print axioms Relay.active_price
#print axioms Relay.full_slack
#print axioms Relay.attained
#print axioms Relay.unique_tight
#print axioms Relay.binding
#print axioms Relay.indispensable
