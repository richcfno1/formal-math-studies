import Main

open Capped Finset

/- The union of two independent uniform subsets of one point has
   three ordered preimages for the singleton and one for the empty set. -/
example : unionCount ((univ : Family Unit) ×ˢ (univ : Family Unit)) {()} = 3 := by decide
example : unionCount ((univ : Family Unit) ×ˢ (univ : Family Unit)) ∅ = 1 := by decide
example : deg (univ : Family Unit) () = 1 := by decide

example : width 2 = 48 := by decide
example : retained 2 = 32 := by decide
example : HighEntropyTest (99/100) ↔ Frankl := (frankl_iff_high (by norm_num)).symm

#print Capped.unionCount
#print Capped.unionMass
#print Capped.unionEntropy
#print Capped.Family
#print Capped.Closed
#print Capped.deg
#print Capped.System
#print Capped.Preserves
#print Capped.Suppresses
#print Capped.flatten
#print Capped.box
#print Capped.part
#print Capped.free
#print Capped.Ground
#print Capped.Rows
#print Capped.forced
#print Capped.bits
#print Capped.layer
#print Capped.layers
#print Capped.reps
#print Capped.width
#print Capped.retained
#print Capped.primary
#print Capped.extra
#print Capped.frequency
#print Capped.UniformLoss
#print Capped.Transitive
#print Capped.Separates
#print Capped.Symmetric.Point
#print Capped.Symmetric.project
#print Capped.Symmetric.reduced
#print Capped.Symmetric.liftData
#print Capped.Symmetric.liftGround
#print Capped.Symmetric.liftPoint
#print Capped.Payload.free
#print Capped.Payload.cell
#print Capped.Payload.rows
#print Capped.block
#print Capped.tensor
#print Capped.power
#print Capped.mix
#print Capped.spanRows
#print Capped.Frankl
#print Capped.HighEntropyTest

#check Capped.sum_count
#check Capped.sum_mass
#check Capped.surprisal_nonneg
#check Capped.tangent
#check Capped.rectangle_lower
#check Capped.disjoint_count
#check Capped.entropy_lower
#check Capped.mem_part
#check Capped.part_union
#check Capped.part_flatten
#check Capped.flatten_part
#check Capped.mem_box
#check Capped.flat_inj
#check Capped.box_card
#check Capped.box_deg
#check Capped.box_fiber
#check Capped.free_card
#check Capped.free_single
#check Capped.free_pair
#check Capped.choose_step
#check Capped.count_step
#check Capped.free_gap
#check Capped.pair_ratio
#check Capped.marker_forced
#check Capped.data_forced
#check Capped.marker_bits
#check Capped.data_bits
#check Capped.disjoint_bits
#check Capped.mem_layer
#check Capped.bits_card
#check Capped.layer_card
#check Capped.forced_union
#check Capped.available_union
#check Capped.union_mem
#check Capped.tag
#check Capped.layer_disjoint
#check Capped.layer_sub
#check Capped.layers_closed
#check Capped.recover
#check Capped.pair_count
#check Capped.width_lower
#check Capped.retained_ratio
#check Capped.primary_sub
#check Capped.primary_card
#check Capped.primary_disjoint
#check Capped.distinct_bits
#check Capped.retained_bits
#check Capped.union_fibers
#check Capped.entropy_estimate
#check Capped.layer_size_gap
#check Capped.extra_card
#check Capped.size_lower
#check Capped.layers_split
#check Capped.cover_size
#check Capped.size_upper
#check Capped.few_positions
#check Capped.degree_upper
#check Capped.log_size
#check Capped.compare_rate
#check Capped.rate
#check Capped.choose_size
#check Capped.finite_example
#check Capped.capped_counterexample
#check Capped.no_uniform_loss
#check Capped.Symmetric.mem_project
#check Capped.Symmetric.project_union
#check Capped.Symmetric.project_inj
#check Capped.Symmetric.proj_card
#check Capped.Transitive.equal
#check Capped.Symmetric.proj_sub
#check Capped.Symmetric.reduced_closed
#check Capped.Symmetric.proj_degree
#check Capped.Symmetric.proj_fibers
#check Capped.Symmetric.separates
#check Capped.Symmetric.proj_disjoint
#check Capped.Symmetric.extra_card_lt
#check Capped.Symmetric.reduced_size_lt
#check Capped.Symmetric.insert_point
#check Capped.Symmetric.half_projected_layer
#check Capped.Symmetric.majority
#check Capped.Symmetric.pointed_perm
#check Capped.Symmetric.liftData_apply
#check Capped.Symmetric.lift_forced
#check Capped.Symmetric.lift_bits
#check Capped.Symmetric.layer_image
#check Capped.Symmetric.project_image
#check Capped.Symmetric.reduced_image
#check Capped.Symmetric.transitive
#check Capped.Symmetric.estimates
#check Capped.transitive_counterexample
#check Capped.Payload.free_card
#check Capped.Payload.free_single
#check Capped.Payload.choose_step
#check Capped.Payload.free_pair
#check Capped.Payload.count_step
#check Capped.Payload.free_le
#check Capped.Payload.cell_card
#check Capped.Payload.rows_card
#check Capped.Payload.rows_single
#check Capped.Payload.cell_closed
#check Capped.Payload.rows_closed
#check Capped.Payload.unused
#check Capped.Payload.row_deg_le
#check Capped.Payload.rows_low
#check Capped.Payload.empty_right
#check Capped.Payload.empty_left
#check Capped.Payload.cell_fiber
#check Capped.Payload.rows_preserve
#check Capped.payload
#check Capped.distinguish
#check Capped.block_single
#check Capped.weighted_sum
#check Capped.deg_split
#check Capped.block_pos
#check Capped.aux_low
#check Capped.auxiliary
#check Capped.choose_odd
#check Capped.slack
#check Capped.choose_k
#check Capped.choose_t
#check Capped.amplification
#check Capped.pack_inj
#check Capped.tensor_card
#check Capped.tensor_left
#check Capped.tensor_right
#check Capped.split_union
#check Capped.recombine
#check Capped.mem_tensor
#check Capped.tensor_fiber
#check Capped.power_card
#check Capped.power_deg
#check Capped.mix_single
#check Capped.mix_disjoint
#check Capped.System.powers
#check Capped.mix_closed
#check Capped.Preserves.powers
#check Capped.mix_fiber
#check Capped.low_arith
#check Capped.mix_low
#check Capped.span_single
#check Capped.span_upper
#check Capped.mix_gap
#check Capped.mix_size
#check Capped.Suppresses.two
#check Capped.produce
#check Capped.used
#check Capped.amplify_counterexample
#check Capped.frankl_iff_high
#check Capped.UniformLoss.frankl
#check Capped.unionEntropy_le

#print axioms Capped.sum_count
#print axioms Capped.sum_mass
#print axioms Capped.surprisal_nonneg
#print axioms Capped.tangent
#print axioms Capped.rectangle_lower
#print axioms Capped.disjoint_count
#print axioms Capped.entropy_lower
#print axioms Capped.mem_part
#print axioms Capped.part_union
#print axioms Capped.part_flatten
#print axioms Capped.flatten_part
#print axioms Capped.mem_box
#print axioms Capped.flat_inj
#print axioms Capped.box_card
#print axioms Capped.box_deg
#print axioms Capped.box_fiber
#print axioms Capped.free_card
#print axioms Capped.free_single
#print axioms Capped.free_pair
#print axioms Capped.choose_step
#print axioms Capped.count_step
#print axioms Capped.free_gap
#print axioms Capped.pair_ratio
#print axioms Capped.marker_forced
#print axioms Capped.data_forced
#print axioms Capped.marker_bits
#print axioms Capped.data_bits
#print axioms Capped.disjoint_bits
#print axioms Capped.mem_layer
#print axioms Capped.bits_card
#print axioms Capped.layer_card
#print axioms Capped.forced_union
#print axioms Capped.available_union
#print axioms Capped.union_mem
#print axioms Capped.tag
#print axioms Capped.layer_disjoint
#print axioms Capped.layer_sub
#print axioms Capped.layers_closed
#print axioms Capped.recover
#print axioms Capped.pair_count
#print axioms Capped.width_lower
#print axioms Capped.retained_ratio
#print axioms Capped.primary_sub
#print axioms Capped.primary_card
#print axioms Capped.primary_disjoint
#print axioms Capped.distinct_bits
#print axioms Capped.retained_bits
#print axioms Capped.union_fibers
#print axioms Capped.entropy_estimate
#print axioms Capped.layer_size_gap
#print axioms Capped.extra_card
#print axioms Capped.size_lower
#print axioms Capped.layers_split
#print axioms Capped.cover_size
#print axioms Capped.size_upper
#print axioms Capped.few_positions
#print axioms Capped.degree_upper
#print axioms Capped.log_size
#print axioms Capped.compare_rate
#print axioms Capped.rate
#print axioms Capped.choose_size
#print axioms Capped.finite_example
#print axioms Capped.capped_counterexample
#print axioms Capped.no_uniform_loss
#print axioms Capped.Symmetric.mem_project
#print axioms Capped.Symmetric.project_union
#print axioms Capped.Symmetric.project_inj
#print axioms Capped.Symmetric.proj_card
#print axioms Capped.Transitive.equal
#print axioms Capped.Symmetric.proj_sub
#print axioms Capped.Symmetric.reduced_closed
#print axioms Capped.Symmetric.proj_degree
#print axioms Capped.Symmetric.proj_fibers
#print axioms Capped.Symmetric.separates
#print axioms Capped.Symmetric.proj_disjoint
#print axioms Capped.Symmetric.extra_card_lt
#print axioms Capped.Symmetric.reduced_size_lt
#print axioms Capped.Symmetric.insert_point
#print axioms Capped.Symmetric.half_projected_layer
#print axioms Capped.Symmetric.majority
#print axioms Capped.Symmetric.pointed_perm
#print axioms Capped.Symmetric.liftData_apply
#print axioms Capped.Symmetric.lift_forced
#print axioms Capped.Symmetric.lift_bits
#print axioms Capped.Symmetric.layer_image
#print axioms Capped.Symmetric.project_image
#print axioms Capped.Symmetric.reduced_image
#print axioms Capped.Symmetric.transitive
#print axioms Capped.Symmetric.estimates
#print axioms Capped.transitive_counterexample
#print axioms Capped.Payload.free_card
#print axioms Capped.Payload.free_single
#print axioms Capped.Payload.choose_step
#print axioms Capped.Payload.free_pair
#print axioms Capped.Payload.count_step
#print axioms Capped.Payload.free_le
#print axioms Capped.Payload.cell_card
#print axioms Capped.Payload.rows_card
#print axioms Capped.Payload.rows_single
#print axioms Capped.Payload.cell_closed
#print axioms Capped.Payload.rows_closed
#print axioms Capped.Payload.unused
#print axioms Capped.Payload.row_deg_le
#print axioms Capped.Payload.rows_low
#print axioms Capped.Payload.empty_right
#print axioms Capped.Payload.empty_left
#print axioms Capped.Payload.cell_fiber
#print axioms Capped.Payload.rows_preserve
#print axioms Capped.payload
#print axioms Capped.distinguish
#print axioms Capped.block_single
#print axioms Capped.weighted_sum
#print axioms Capped.deg_split
#print axioms Capped.block_pos
#print axioms Capped.aux_low
#print axioms Capped.auxiliary
#print axioms Capped.choose_odd
#print axioms Capped.slack
#print axioms Capped.choose_k
#print axioms Capped.choose_t
#print axioms Capped.amplification
#print axioms Capped.pack_inj
#print axioms Capped.tensor_card
#print axioms Capped.tensor_left
#print axioms Capped.tensor_right
#print axioms Capped.split_union
#print axioms Capped.recombine
#print axioms Capped.mem_tensor
#print axioms Capped.tensor_fiber
#print axioms Capped.power_card
#print axioms Capped.power_deg
#print axioms Capped.mix_single
#print axioms Capped.mix_disjoint
#print axioms Capped.System.powers
#print axioms Capped.mix_closed
#print axioms Capped.Preserves.powers
#print axioms Capped.mix_fiber
#print axioms Capped.low_arith
#print axioms Capped.mix_low
#print axioms Capped.span_single
#print axioms Capped.span_upper
#print axioms Capped.mix_gap
#print axioms Capped.mix_size
#print axioms Capped.Suppresses.two
#print axioms Capped.produce
#print axioms Capped.used
#print axioms Capped.amplify_counterexample
#print axioms Capped.frankl_iff_high
#print axioms Capped.UniformLoss.frankl
#print axioms Capped.unionEntropy_le
