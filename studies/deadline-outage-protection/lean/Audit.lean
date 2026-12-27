import Main

-- Cuts
#print Outage.Schedule
#print axioms Outage.Schedule
#print Outage.Feasible
#print axioms Outage.Feasible
#print Outage.Robust
#print axioms Outage.Robust
#print Outage.slots
#print axioms Outage.slots
#print Outage.Demand
#print axioms Outage.Demand
#print axioms Outage.hall
#print axioms Outage.nominal
#print axioms Outage.demand_iff
#check Outage.cut_test
#print axioms Outage.cut_test

-- Intervals
#print Outage.Block
#print axioms Outage.Block
#print Outage.Windows
#print axioms Outage.Windows
#print Outage.inside
#print axioms Outage.inside
#print axioms Outage.split_gap
#check Outage.interval_hall
#print axioms Outage.interval_hall
#check Outage.interval_test
#print axioms Outage.interval_test

-- Witness
#print Outage.pastSet
#print axioms Outage.pastSet
#print Outage.tail
#print axioms Outage.tail
#print axioms Outage.prefix_next
#print axioms Outage.prefix_balance
#check Outage.critical
#print axioms Outage.critical
#print axioms Outage.exchange

-- Protect
#print Outage.prune
#print axioms Outage.prune
#print axioms Outage.prune_spec
#print axioms Outage.prune_past
#print Outage.Best
#print axioms Outage.Best
#check Outage.prefix_minimum
#print axioms Outage.prefix_minimum
#print axioms Outage.more_protection
#print axioms Outage.all_slots

-- Tariffs
#print axioms Outage.count_prices
#print axioms Outage.tariff
#check Outage.cheapest
#print axioms Outage.cheapest
#check Outage.stronger
#print axioms Outage.stronger

-- Priority
#print Outage.deadline
#print axioms Outage.deadline
#print Outage.Priority
#print axioms Outage.Priority
#print axioms Outage.priority_exists
#print Outage.Greedy
#print axioms Outage.Greedy
#print Outage.penalty
#print axioms Outage.penalty
#print axioms Outage.delay
#print axioms Outage.profitable

-- Dispatch
#print axioms Outage.cheapest_schedule
#print axioms Outage.busy
#check Outage.edf
#print axioms Outage.edf

-- Policy
#print Outage.SamePast
#print axioms Outage.SamePast
#print Outage.SameInput
#print axioms Outage.SameInput
#print axioms Outage.same_flip
#print axioms Outage.next_action
#check Outage.causal
#print axioms Outage.causal
#print Outage.Admissible
#print axioms Outage.Admissible
#print Outage.Policy
#print axioms Outage.Policy
#check Outage.online
#print axioms Outage.online

-- Chain
#print Outage.segment
#print axioms Outage.segment
#print Outage.chain
#print axioms Outage.chain
#print axioms Outage.chain_windows
#print axioms Outage.size_segment
#print axioms Outage.private_slots
#print Outage.Hits
#print axioms Outage.Hits
#print axioms Outage.single
#print axioms Outage.chain_test

-- Contacts
#print Outage.Cover
#print axioms Outage.Cover
#print Outage.pins
#print axioms Outage.pins
#print axioms Outage.pin_mem
#print axioms Outage.pin_size
#print axioms Outage.pins_cover
#check Outage.cover_unique
#print axioms Outage.cover_unique
#print axioms Outage.cover_bound

-- Instability
#print Outage.Opt
#print axioms Outage.Opt
#print axioms Outage.seven
#print axioms Outage.eight
#print axioms Outage.seven_opt
#print axioms Outage.eight_opt
#check Outage.relocation
#print axioms Outage.relocation

-- Routes
#print Outage.Move
#print axioms Outage.Move
#print Outage.Route
#print axioms Outage.Route
#print axioms Outage.move_back
#print axioms Outage.move_size
#print axioms Outage.route_append
#print axioms Outage.route_reverse
#print axioms Outage.route_lower
#print axioms Outage.nearer
#print axioms Outage.equal_differences
#check Outage.shortest
#print axioms Outage.shortest

-- Upgrade
#check Outage.optimal_routes
#print axioms Outage.optimal_routes
#check Outage.immutable_lower
#print axioms Outage.immutable_lower
#check Outage.immutable
#print axioms Outage.immutable
#check Outage.optimal_policy
#print axioms Outage.optimal_policy

-- Small
#print Outage.Minimal
#print axioms Outage.Minimal
#print axioms Outage.all_test
#print axioms Outage.inside_union
#print axioms Outage.missing
#print axioms Outage.witness_slot
#print axioms Outage.collision
#check Outage.local_small
#print axioms Outage.local_small

-- Overlap
#print Outage.Covers
#print axioms Outage.Covers
#print Outage.Irredundant
#print axioms Outage.Irredundant
#print axioms Outage.thin_cover
#print axioms Outage.two_at
#print axioms Outage.double_count
#check Outage.factor_two
#print axioms Outage.factor_two

-- Ratio
#check Outage.local_large
#print axioms Outage.local_large
#print Outage.forks
#print axioms Outage.forks
#print axioms Outage.fork_windows
#print axioms Outage.fork_test
#check Outage.fork_sharp
#print axioms Outage.fork_sharp
#check Outage.local_iff
#print axioms Outage.local_iff

-- Main
