import Main

/-! Inspect the model, public claims and dependencies of every proof. -/

#print Theta.avg
#print Theta.energy
#print Theta.Host
#print Theta.Tree
#print Theta.edges
#print Theta.step
#print Theta.walk
#print Theta.deg
#print Theta.p
#print Theta.variance
#print Theta.root
#print Theta.path
#print Theta.theta
#print Theta.cut
#print Theta.Spine
#print Theta.len
#print Theta.extra
#print Theta.treeOf
#print Theta.kernel
#print Theta.moment
#print Theta.hs
#print Theta.size
#print Theta.fluct
#print Theta.surplus
#print Theta.MarkTree
#print Theta.MarkSpine
#print Theta.forgetTree
#print Theta.forgetSpine
#print Theta.TreeMarks
#print Theta.Marks
#print Theta.pinWeight
#print Theta.markRoot
#print Theta.markKernel
#print Theta.markMoment
#print Theta.stat
#print Theta.trans
#print Theta.chain
#print Theta.normSq
#print Theta.spineLog
#print Theta.tiltedRoot
#print Theta.baseTest
#print Theta.dualTest
#print Theta.endpoint
#print Theta.joint
#print Theta.jointKL
#print Theta.degKL
#print Theta.logGap
#print Theta.bias
#print Theta.testLog
#print Theta.evenTheta
#print Theta.arm
#print Theta.bunch
#print Theta.tailSpine
#print Theta.prependSpine
#print Theta.paired
#print Theta.Probe
#print Theta.block
#print Theta.corner
#print Theta.evenPart
#print Theta.oddPart
#print Theta.partners
#print Theta.pairCount
#print Theta.leading
#print Theta.signTest
#print Theta.oneScore
#print Theta.pairScore
#print Theta.centeredPath
#print Theta.pathGap
#print Theta.stretch
#print Theta.flat
#print Theta.Rectangular
#print Theta.involutionHost
#print Theta.spike
#print Theta.ValidWeights
#print Theta.Test
#print Theta.CutCoefficient
#print Theta.OperatorCoefficient
#print Theta.Admissible

#check Theta.tree_gap_scaled
#check Theta.kernel_error
#check Theta.surplus_split
#check Theta.spine_operator
#check Theta.markKernel_avg
#check Theta.moment_le_markMoment
#check Theta.tilt_entropy
#check Theta.log_moment_test
#check Theta.endpoint_dual
#check Theta.joint_ge_twice
#check Theta.gluing_entropy
#check Theta.entropy_region
#check Theta.entropy_equality
#check Theta.involution_equality
#check Theta.mixing_bound
#check Theta.cut_log
#check Theta.marked_entropy
#check Theta.marked_cut
#check Theta.spine_equality
#check Theta.spine_sharp_local
#check Theta.spine_sharp
#check Theta.fold_theta
#check Theta.theta_lower
#check Theta.theta_cut
#check Theta.theta_linear
#check Theta.theta_operator
#check Theta.theta_equality
#check Theta.theta_threshold
#check Theta.regular_pairs
#check Theta.regular_operator
#check Theta.regular_cut
#check Theta.best_cut
#check Theta.best_operator
#check Theta.block_expansion
#check Theta.theta_sharp_local
#check Theta.regular_cut_obstruction
#check Theta.regular_obstruction_even
#check Theta.example_threshold
#check Theta.example_coefficient

-- Base
#print axioms Theta.avg_add
#print axioms Theta.avg_sub
#print axioms Theta.avg_mul
#print axioms Theta.avg_mul_right
#print axioms Theta.avg_const
#print axioms Theta.avg_swap
#print axioms Theta.avg_mono
#print axioms Theta.avg_nonneg
#print axioms Theta.energy_nonneg
#print axioms Theta.avg_cs
#print axioms Theta.adjoint
#print axioms Theta.deg_lo
#print axioms Theta.p_lo
#print axioms Theta.root_lo
#print axioms Theta.avg_sq
#print axioms Theta.deg_hi
#print axioms Theta.p_hi
#print axioms Theta.root_hi

-- Spine
#print axioms Theta.len_pos
#print axioms Theta.tree_edges
#print axioms Theta.kernel_lo
#print axioms Theta.kernel_root

-- Power
#print axioms Theta.ratio_gain
#print axioms Theta.logconvex_gain
#print axioms Theta.walk_logconvex
#print axioms Theta.power_gain
#print axioms Theta.step_center
#print axioms Theta.center_energy_eq
#print axioms Theta.center_energy
#print axioms Theta.variance_le_one
#print axioms Theta.regular_gain
#print axioms Theta.center_cost
#print axioms Theta.center_gain

-- TreeEntropy
#print axioms Theta.log_tangent
#print axioms Theta.entropy_quad
#print axioms Theta.avg_step_deg
#print axioms Theta.root_zero_edges
#print axioms Theta.avg_pos_at
#print axioms Theta.neighbor_deg_pos
#print axioms Theta.root_pos
#print axioms Theta.edge_log_bound
#print axioms Theta.tree_entropy
#print axioms Theta.degree_entropy_gap
#print axioms Theta.root_tangent
#print axioms Theta.tree_entropy_gain
#print axioms Theta.tree_gap_scaled
#print axioms Theta.tree_gap
#print axioms Theta.tree_lower

-- Approx
#print axioms Theta.avg_pair
#print axioms Theta.energy_mono
#print axioms Theta.energy_mul
#print axioms Theta.energy_add
#print axioms Theta.product_error
#print axioms Theta.step_sq
#print axioms Theta.contraction
#print axioms Theta.branch_error

-- Kernel
#print axioms Theta.hs_rows
#print axioms Theta.hs_cols
#print axioms Theta.hs_nonneg
#print axioms Theta.hs_left
#print axioms Theta.hs_right
#print axioms Theta.product_le_one
#print axioms Theta.kernel_hi
#print axioms Theta.kernel_error

-- Surplus
#print axioms Theta.quadratic_tangent
#print axioms Theta.fluct_nonneg
#print axioms Theta.moment_tangent
#print axioms Theta.surplus_lower
#print axioms Theta.surplus_split

-- Marked
#print axioms Theta.pinWeight_lo
#print axioms Theta.markRoot_lo
#print axioms Theta.markKernel_lo
#print axioms Theta.avg_marks_prod
#print axioms Theta.pinWeight_avg
#print axioms Theta.markRoot_avg
#print axioms Theta.markKernel_avg
#print axioms Theta.pin_power_pair
#print axioms Theta.avg_pin_power
#print axioms Theta.moment_le_markMoment

-- Markov

-- WalkLaws
#print axioms Theta.stat_add
#print axioms Theta.stat_sub
#print axioms Theta.stat_mul
#print axioms Theta.stat_const
#print axioms Theta.stat_mono
#print axioms Theta.trans_add
#print axioms Theta.trans_sub
#print axioms Theta.trans_const
#print axioms Theta.trans_mul
#print axioms Theta.trans_mono
#print axioms Theta.chain_const
#print axioms Theta.chain_add
#print axioms Theta.chain_mul
#print axioms Theta.chain_mono
#print axioms Theta.deg_trans
#print axioms Theta.stat_trans
#print axioms Theta.stat_chain

-- CutGain
#print axioms Theta.normSq_nonneg
#print axioms Theta.normSq_bound
#print axioms Theta.stat_cs
#print axioms Theta.trans_adjoint
#print axioms Theta.chain_logconvex
#print axioms Theta.chain_gain
#print axioms Theta.stat_test
#print axioms Theta.even_add_bound
#print axioms Theta.cut_stat
#print axioms Theta.avg_interval
#print axioms Theta.center_interval
#print axioms Theta.cut_gain

-- Tilt
#print axioms Theta.tiltedRoot_link
#print axioms Theta.tiltedRoot_extend
#print axioms Theta.tilt_change
#print axioms Theta.tilt_step
#print axioms Theta.tiltedRoot_bound
#print axioms Theta.spineLog_stat
#print axioms Theta.tilt_entropy
#print axioms Theta.tilt

-- Dual
#print axioms Theta.moment_lower
#print axioms Theta.young_nat
#print axioms Theta.moment_holder
#print axioms Theta.baseTest_pow
#print axioms Theta.baseTest_log
#print axioms Theta.dualTest_pos
#print axioms Theta.dualTest_log
#print axioms Theta.dualTest_avg
#print axioms Theta.dualTest_endpoint

-- Endpoint
#print axioms Theta.joint_nonneg
#print axioms Theta.trans_integral
#print axioms Theta.chain_pin
#print axioms Theta.endpoint_joint
#print axioms Theta.joint_avg
#print axioms Theta.joint_row
#print axioms Theta.joint_col
#print axioms Theta.smooth_log_test
#print axioms Theta.endpoint_dual
#print axioms Theta.endpoint_le_KL
#print axioms Theta.jointKL_nonneg

-- Information
#print axioms Theta.degKL_nonneg
#print axioms Theta.moment_pos
#print axioms Theta.log_moment_test

-- Hoeffding
#print axioms Theta.exp_chord
#print axioms Theta.tangent_min
#print axioms Theta.bernoulli_bound
#print axioms Theta.mgf_bound

-- Mixing
#print axioms Theta.testLog_mean
#print axioms Theta.testLog_valid
#print axioms Theta.mixing_bound
#print axioms Theta.single_test
#print axioms Theta.cut_log
#print axioms Theta.transfer_log

-- ThetaFold
#print axioms Theta.path_test
#print axioms Theta.path_symm
#print axioms Theta.walk_stack
#print axioms Theta.path_mid
#print axioms Theta.arm_edges
#print axioms Theta.bunch_edges
#print axioms Theta.arm_walk
#print axioms Theta.arm_avg
#print axioms Theta.tail_stats
#print axioms Theta.prepend_stats
#print axioms Theta.tail_kernel
#print axioms Theta.prepend_kernel
#print axioms Theta.paired_cons
#print axioms Theta.paired_project
#print axioms Theta.folded_kernel
#print axioms Theta.fold_theta

-- Sharp
#print axioms Theta.block_density
#print axioms Theta.block_cut
#print axioms Theta.block_path
#print axioms Theta.block_theta
#print axioms Theta.even_cons
#print axioms Theta.odd_cons
#print axioms Theta.parity_bounds
#print axioms Theta.odd_bound
#print axioms Theta.even_bound
#print axioms Theta.block_lower
#print axioms Theta.block_upper
#print axioms Theta.small_probe
#print axioms Theta.theta_sharp_local
#print axioms Theta.theta_sharp
#print axioms Theta.partners_zero
#print axioms Theta.pairCount_zero
#print axioms Theta.pairCount_pos_iff
#print axioms Theta.leading_add
#print axioms Theta.leading_shift
#print axioms Theta.leading_partners
#print axioms Theta.leading_pairs
#print axioms Theta.pair_residual
#print axioms Theta.odd_residual
#print axioms Theta.even_residual
#print axioms Theta.block_expansion
#print axioms Theta.block_regular
#print axioms Theta.sign_unit
#print axioms Theta.sign_response
#print axioms Theta.regular_obstruction_local
#print axioms Theta.regular_obstruction
#print axioms Theta.partners_double
#print axioms Theta.pairCount_double
#print axioms Theta.regular_even_probe
#print axioms Theta.regular_obstruction_even

-- Regular
#print axioms Theta.oneScore_mono
#print axioms Theta.pairScore_mono
#print axioms Theta.regular_root
#print axioms Theta.paired_eq_theta
#print axioms Theta.centered_comp
#print axioms Theta.paired_split
#print axioms Theta.regular_project
#print axioms Theta.regular_partners
#print axioms Theta.regular_pairs

-- Count
#print axioms Theta.score_shift
#print axioms Theta.oneScore_count
#print axioms Theta.pairScore_count
#print axioms Theta.stretch_energy
#print axioms Theta.stretch_response
#print axioms Theta.regular_mean
#print axioms Theta.indicator_scale
#print axioms Theta.corner_range
#print axioms Theta.regular_cut_obstruction

-- Operator
#print axioms Theta.path_test_energy
#print axioms Theta.regular_operator
#print axioms Theta.regular_cut
#print axioms Theta.spine_path_gap
#print axioms Theta.combine_gap
#print axioms Theta.spine_operator

-- Applications
#print axioms Theta.gluing_entropy
#print axioms Theta.marked_entropy
#print axioms Theta.marked_cut
#print axioms Theta.theta_cut
#print axioms Theta.theta_lower
#print axioms Theta.theta_operator
#print axioms Theta.regular_coefficient
#print axioms Theta.regular_operator_coefficient

-- FlatWalk
#print axioms Theta.path_lo
#print axioms Theta.regular_path_avg
#print axioms Theta.path_row_step
#print axioms Theta.flat_preceding_energy
#print axioms Theta.path_follow
#print axioms Theta.regular_neighbor
#print axioms Theta.flat_neighbor
#print axioms Theta.flat_step
#print axioms Theta.flat_descend

-- Rectangle
#print axioms Theta.rectangle_rows
#print axioms Theta.rectangle_neighbor
#print axioms Theta.path_eq_of_row
#print axioms Theta.rectangle_step
#print axioms Theta.rectangle_period
#print axioms Theta.rectangle_flat
#print axioms Theta.involution_support
#print axioms Theta.involution_rectangle
#print axioms Theta.involution_degree
#print axioms Theta.involution_density
#print axioms Theta.involution_flat
#print axioms Theta.boolean_rectangles

-- SpineSharp
#print axioms Theta.regular_kernel
#print axioms Theta.regular_moment
#print axioms Theta.regular_surplus
#print axioms Theta.block_spine_upper
#print axioms Theta.spine_sharp_local
#print axioms Theta.spine_sharp

-- Renyi
#print axioms Theta.chain_regular
#print axioms Theta.joint_regular
#print axioms Theta.regular_joint_moment
#print axioms Theta.renyi_tangent
#print axioms Theta.renyi_density
#print axioms Theta.renyi_equality

-- Rigidity
#print axioms Theta.regular_degKL
#print axioms Theta.joint_flat
#print axioms Theta.flat_rectangle
#print axioms Theta.entropy_equality
#print axioms Theta.involution_equality

-- Mutual
#print axioms Theta.degree_marginal
#print axioms Theta.joint_ge_twice

-- Spike
#print axioms Theta.spike_entry
#print axioms Theta.spike_degree
#print axioms Theta.spike_density
#print axioms Theta.log_four
#print axioms Theta.spike_degree_kl
#print axioms Theta.spike_chain
#print axioms Theta.spike_joint_kl
#print axioms Theta.spike_root
#print axioms Theta.spike_kernel
#print axioms Theta.spike_moment
#print axioms Theta.spike_gap
#print axioms Theta.spike_attains

-- Tradeoff
#print axioms Theta.regular_witness
#print axioms Theta.entropy_region

-- Optimal
#print axioms Theta.best_cut
#print axioms Theta.best_operator
#print axioms Theta.cut_unit
#print axioms Theta.theta_linear
#print axioms Theta.theta_threshold

-- Main
#print axioms Theta.zero_density
#print axioms Theta.cut_singleton
#print axioms Theta.forced_constant
#print axioms Theta.constant_path
#print axioms Theta.constant_theta
#print axioms Theta.theta_equality
#print axioms Theta.spine_equality
#print axioms Theta.example_threshold
#print axioms Theta.example_coefficient
