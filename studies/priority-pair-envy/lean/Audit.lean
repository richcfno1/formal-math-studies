import Main

/- Priority -/
#print Priority.Ranking
#print Priority.takeBest
#print Priority.rest
#print Priority.Near
#print Priority.Scene
#print Priority.walk
#print Priority.stock
#print Priority.later
#print Priority.Honest
#print Priority.pay
#print Priority.flag
#print Priority.demand
#print Priority.binary

#check Priority.cuts

#print axioms Priority.pick_one
#print axioms Priority.pick_mem
#print axioms Priority.pick_exists
#print axioms Priority.pick_mono
#print axioms Priority.rest_mono
#print axioms Priority.rest_near
#print axioms Priority.near_step
#print axioms Priority.stock_step
#print axioms Priority.stock_nested
#print axioms Priority.stock_walk
#print axioms Priority.walk_near
#print axioms Priority.after_near
#print axioms Priority.after_subset
#print axioms Priority.flag_yes
#print axioms Priority.flag_no
#print axioms Priority.binary_pay
#print axioms Priority.hits
#print axioms Priority.sub_demand
#print axioms Priority.near_demand
#print axioms Priority.rest_count
#print axioms Priority.cutoff
#print axioms Priority.cuts

/- Lottery -/
#print Priority.Lottery
#print Priority.tri
#print Priority.size
#print Priority.row
#print Priority.test
#print Priority.Pass
#print Priority.entry
#print Priority.envy
#print Priority.Fair

#check Priority.entry_bound
#check Priority.envelope

#print axioms Priority.tri_mono
#print axioms Priority.tri_congr
#print axioms Priority.tri_add
#print axioms Priority.tri_scale
#print axioms Priority.size_nn
#print axioms Priority.flag_mono
#print axioms Priority.other_at_most
#print axioms Priority.entry_bound
#print axioms Priority.binary_bound
#print axioms Priority.pay_scale
#print axioms Priority.envy_scale
#print axioms Priority.envelope
#print axioms Priority.sufficient

/- Witness -/
#print Priority.first
#print Priority.target
#print Priority.value
#print Priority.pile
#print Priority.script

#check Priority.scripted_entry
#check Priority.fair_iff

#print axioms Priority.mem_pile
#print axioms Priority.pick_target
#print axioms Priority.pick_first
#print axioms Priority.rest_low
#print axioms Priority.rest_A
#print axioms Priority.rest_B
#print axioms Priority.paid_B
#print axioms Priority.paid_A
#print axioms Priority.scripted_walk
#print axioms Priority.scripted_stock
#print axioms Priority.scripted_A
#print axioms Priority.scripted_B
#print axioms Priority.scripted_entry
#print axioms Priority.scripted_envy
#print axioms Priority.script_honest
#print axioms Priority.necessary
#print axioms Priority.fair_iff

/- Stability -/
#print Priority.flip
#print Priority.both
#print Priority.cut
#print Priority.bias
#print Priority.apart
#print Priority.Blocks
#print Priority.spaced

#check Priority.cut_bound
#check Priority.bias_bound
#check Priority.block_rigidity
#check Priority.symmetric_iff
#check Priority.apart_bound
#check Priority.apart_sharp

#print axioms Priority.cut_eq
#print axioms Priority.bias_eq
#print axioms Priority.bias_flip
#print axioms Priority.cut_bound
#print axioms Priority.bias_bound
#print axioms Priority.mass_below_cut
#print axioms Priority.off_zero
#print axioms Priority.diag_zero
#print axioms Priority.blocks_fair
#print axioms Priority.block_rigidity
#print axioms Priority.symmetric_iff
#print axioms Priority.count_cuts
#print axioms Priority.apart_eq
#print axioms Priority.apart_bound
#print axioms Priority.spaced_eval
#print axioms Priority.apart_sharp

/- Uniform -/
#print Priority.flat
#print Priority.chart
#print Priority.frontier
#print Priority.peak

#check Priority.test_chart
#check Priority.uniform_iff
#check Priority.additive_iff
#check Priority.peak_iff
#check Priority.peak_exists
#check Priority.peak_test

#print axioms Priority.sum_flag
#print axioms Priority.mass_flat
#print axioms Priority.trim_test
#print axioms Priority.column
#print axioms Priority.test_chart
#print axioms Priority.last_test
#print axioms Priority.chart_bound
#print axioms Priority.uniform_iff
#print axioms Priority.additive_best
#print axioms Priority.additive_iff
#print axioms Priority.peak_iff
#print axioms Priority.peak_exists
#print axioms Priority.peak_test

/- Main -/
#print Priority.Balanced
#print Priority.Anonymous
#print Priority.Pair
#print Priority.Orders
#print Priority.spot
#print Priority.cell
#print Priority.marginal

#check Priority.anonymous_sum
#check Priority.minimax
#check Priority.equalizers
#check Priority.orders_balanced
#check Priority.order_minimax
#check Priority.marginal_size
#check Priority.bad_ordered_pair

#print axioms Priority.tri_sum
#print axioms Priority.test_sum
#print axioms Priority.size_sum
#print axioms Priority.anonymous_script
#print axioms Priority.anonymous_sum
#print axioms Priority.minimax
#print axioms Priority.equalizers
#print axioms Priority.cell_nn
#print axioms Priority.orders_balanced
#print axioms Priority.order_minimax
#print axioms Priority.atom_mass
#print axioms Priority.marginal_size
#print axioms Priority.bad_ordered_pair

/- Full orders -/
#print Priority.Order
#print Priority.slot
#print Priority.pack
#print Priority.layout
#print Priority.uniformOrder
#print Priority.front
#print Priority.total
#print Priority.weight
#print Priority.fullEnvy
#print Priority.ByName
#print Priority.FullFair
#check Priority.outsider_slot
#check Priority.condition
#check Priority.fair_full
#check Priority.full_lower
#check Priority.full_minimax
#check Priority.full_iff
#print axioms Priority.fronts
#print axioms Priority.outsider_slot
#print axioms Priority.total_fixed
#print axioms Priority.total_one
#print axioms Priority.condition
#print axioms Priority.uniform_average
#print axioms Priority.anonymous_full
#print axioms Priority.fair_full
#print axioms Priority.full_lower
#print axioms Priority.full_minimax
#print axioms Priority.full_iff
