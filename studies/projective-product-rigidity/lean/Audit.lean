import Main

/-! Public definitions, principal statements, and the dependency audit. -/

#print Projective.Interior
#print Projective.Positive
#print Projective.gap
#print Projective.Cap
#print Projective.Exact
#print Projective.tau
#print Projective.UnitBox
#print Projective.Bonds
#print Projective.loss
#print Projective.factor
#print Projective.Frame
#print Projective.Signs
#print Projective.Split
#print Projective.mass
#print Projective.moment
#print Projective.corr
#print Projective.link
#print Projective.rounded
#print Projective.Coherent
#print Projective.Balanced
#print Projective.energy
#print Projective.scores
#print Projective.Layer
#print Projective.Cascade
#print Projective.composite
#print Projective.budget
#print Projective.carries
#print Projective.localTests
#print Projective.exampleMatrix
#print Projective.Gate
#print Projective.stretch
#print Projective.mix
#print Projective.slice
#print Projective.polarity
#print Projective.weight
#print Projective.Sparse
#print Projective.peak
#print Projective.optimum
#print Projective.gated
#print Projective.thin
#print Projective.pathValue
#print Projective.full
#print Projective.commonCut
#print Projective.tunable
#print Projective.exampleLayer
#print Projective.exampleChain

#check Projective.triple_criterion
#check Projective.chain_criterion
#check Projective.constructive_local
#check Projective.exact_triple_iff
#check Projective.product_equality
#check Projective.submultiplicative
#check Projective.quantitative_product
#check Projective.loss_identity
#check Projective.loss_bound
#check Projective.dispersion_sharp
#check Projective.imbalance_sharp
#check Projective.inverse_estimate
#check Projective.energy_rounding
#check Projective.sign_imbalance
#check Projective.power_criterion
#check Projective.power_entries
#check Projective.small_dimension
#check Projective.square_only
#check Projective.diagonal_optimization
#check Projective.pair_reduction
#check Projective.window_attained
#check Projective.positive_approximation
#check Projective.path_le_budget
#check Projective.tuning_test
#check Projective.tune_iff
#check Projective.unattained

#print axioms Projective.interior_mul
#print axioms Projective.pos_mul
#print axioms Projective.gap_lt
#print axioms Projective.exact_le
#print axioms Projective.exact_unique
#print axioms Projective.exists_exact
#print axioms Projective.tau_exact
#print axioms Projective.tau_eq
#print axioms Projective.factor_pos
#print axioms Projective.loss_identity
#print axioms Projective.loss_bound
#print axioms Projective.loss_zero
#print axioms Projective.dispersion_sharp
#print axioms Projective.imbalance_sharp
#print axioms Projective.sign_sq
#print axioms Projective.sign_box
#print axioms Projective.box_step
#print axioms Projective.frame_of_bounds
#print axioms Projective.frame_exists
#print axioms Projective.frame_rows
#print axioms Projective.frame_cols
#print axioms Projective.link_pos
#print axioms Projective.mass_pos
#print axioms Projective.unit_mul
#print axioms Projective.moment_box
#print axioms Projective.difference_bound
#print axioms Projective.bonds
#print axioms Projective.corr_eq
#print axioms Projective.balanced_split
#print axioms Projective.rounded_signs
#print axioms Projective.rounding
#print axioms Projective.cell
#print axioms Projective.entries
#print axioms Projective.product_loss
#print axioms Projective.product_deficit
#print axioms Projective.product_zero
#print axioms Projective.product_cap
#print axioms Projective.exact_product_iff
#print axioms Projective.corner_rows
#print axioms Projective.corner_cols
#print axioms Projective.matrix_cap_of_split
#print axioms Projective.aligned_last
#print axioms Projective.opposite_rows
#print axioms Projective.middle_shape
#print axioms Projective.sign_sum
#print axioms Projective.pass_frame
#print axioms Projective.exact_triple_iff
#print axioms Projective.scales_forced
#print axioms Projective.coherent_balanced
#print axioms Projective.interior_pow
#print axioms Projective.sign_pow
#print axioms Projective.split_exact
#print axioms Projective.orient
#print axioms Projective.power_entries
#print axioms Projective.balanced_powers
#print axioms Projective.power_cap
#print axioms Projective.power_predecessor
#print axioms Projective.cube_forces_balance
#print axioms Projective.test_iff
#print axioms Projective.all_or_strict
#print axioms Projective.zero_rect
#print axioms Projective.zero_left
#print axioms Projective.transpose_cap
#print axioms Projective.cap_mul
#print axioms Projective.submultiplicative
#print axioms Projective.product_equality
#print axioms Projective.loss_upper
#print axioms Projective.gap_steps
#print axioms Projective.gap_steps_upper
#print axioms Projective.frame_box
#print axioms Projective.bound_cell
#print axioms Projective.product_cells
#print axioms Projective.direct_estimate
#print axioms Projective.inverse_estimate
#print axioms Projective.energy_rounding
#print axioms Projective.sign_imbalance
#print axioms Projective.stability
#print axioms Projective.cascade_cap
#print axioms Projective.carries_iff
#print axioms Projective.cascade_equality
#print axioms Projective.shape_rank
#print axioms Projective.small_minor
#print axioms Projective.same_rows
#print axioms Projective.opposite_labels
#print axioms Projective.compatible_scales
#print axioms Projective.flip_frame
#print axioms Projective.flip_split
#print axioms Projective.flip_balance
#print axioms Projective.aligned_shape
#print axioms Projective.glue_oriented
#print axioms Projective.glue
#print axioms Projective.factors_exact
#print axioms Projective.local_triple
#print axioms Projective.cascade_induction
#print axioms Projective.local_to_global
#print axioms Projective.constructive_local
#print axioms Projective.square_rank_test
#print axioms Projective.example_rank
#print axioms Projective.example_cap
#print axioms Projective.example_square
#print axioms Projective.square_only
#print axioms Projective.small_dimension
#print axioms Projective.two_atoms
#print axioms Projective.pos_stretch
#print axioms Projective.gap_stretch
#print axioms Projective.tau_stretch
#print axioms Projective.mix_entry
#print axioms Projective.pos_mix
#print axioms Projective.pos_slice
#print axioms Projective.pair_reduction
#print axioms Projective.polarity_split
#print axioms Projective.orient_corner
#print axioms Projective.corner_endpoints
#print axioms Projective.binary_rows
#print axioms Projective.binary_cols
#print axioms Projective.binary_optimum
#print axioms Projective.weight_nonneg
#print axioms Projective.slice_cap
#print axioms Projective.max_rectangle
#print axioms Projective.window_upper
#print axioms Projective.lift_gate
#print axioms Projective.window_attained
#print axioms Projective.le_peak
#print axioms Projective.peak_at
#print axioms Projective.thin_gated
#print axioms Projective.gated_positive
#print axioms Projective.optimum_bound
#print axioms Projective.optimum_thin
#print axioms Projective.path_bound
#print axioms Projective.path_optimum
#print axioms Projective.full_gated
#print axioms Projective.perturb
#print axioms Projective.positive_approximation
#print axioms Projective.positive_supremum
#print axioms Projective.stretch_cap
#print axioms Projective.undo_scale
#print axioms Projective.stretch_exact
#print axioms Projective.pull_scale
#print axioms Projective.stretch_rank
#print axioms Projective.balance_any
#print axioms Projective.stretch_frame
#print axioms Projective.tune_iff
#print axioms Projective.full_bound
#print axioms Projective.tuning_induction
#print axioms Projective.tuning_test
#print axioms Projective.path_le_budget
#print axioms Projective.example_value
#print axioms Projective.positive_strict
#print axioms Projective.unattained
#print axioms Projective.exact_at_cap
#print axioms Projective.triple_criterion
#print axioms Projective.chain_criterion
#print axioms Projective.quantitative_product
#print axioms Projective.power_criterion
#print axioms Projective.diagonal_optimization
