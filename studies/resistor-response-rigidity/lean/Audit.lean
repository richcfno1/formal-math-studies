import Main

/- Model, mathematical statements and dependencies. -/

#print Shunt.Net
#print Shunt.nodal
#print Shunt.solve
#print Shunt.voltage
#print Shunt.response
#print Shunt.pulse
#print Shunt.green
#print Shunt.base
#print Shunt.kernel
#print Shunt.flow
#print Shunt.contrast
#print Shunt.ratioGap
#print Shunt.shift
#print Shunt.Binary
#print Shunt.pair
#print Shunt.SparseMatch
#print Shunt.Match
#print Shunt.blend
#print Shunt.Patch
#print Shunt.Hit
#print Shunt.Forced
#print Shunt.middle
#print Shunt.arm
#print Shunt.loss
#print Shunt.direct
#print Shunt.star
#print Shunt.level
#print Shunt.armCurrent
#print Shunt.plus
#print Shunt.duo
#print Shunt.forcedRows
#print Shunt.mismatches
#print Shunt.word
#print Shunt.Meets
#print Shunt.Coverage
#print Shunt.Separated
#print Shunt.Confusable
#print Shunt.Corrects
#print Shunt.Pairs
#print Shunt.allPairs
#print Shunt.mark
#print Shunt.total
#print Shunt.two

#check Shunt.nodal_apply
#check Shunt.maximum_principle
#check Shunt.nodal_injective
#check Shunt.nodal_surjective
#check Shunt.solve_spec
#check Shunt.volt_eq
#check Shunt.volt_bounds
#check Shunt.reciprocity
#check Shunt.response_diff
#check Shunt.base_pos
#check Shunt.flow_pos
#check Shunt.flow_sum
#check Shunt.green_eq
#check Shunt.green_action
#check Shunt.green_symm
#check Shunt.kernel_symm
#check Shunt.green_voltage
#check Shunt.kernel_flow
#check Shunt.contrast_eq
#check Shunt.binary_nn
#check Shunt.pair_binary
#check Shunt.binary_contrast
#check Shunt.contrast_pos
#check Shunt.pair_rule
#check Shunt.sparse_symm
#check Shunt.diag_rule
#check Shunt.entry_rule
#check Shunt.match_of_sparse
#check Shunt.match_diff
#check Shunt.binary_iff
#check Shunt.match_iff
#check Shunt.recover_green
#check Shunt.recover_nodal
#check Shunt.recover_edge
#check Shunt.recover
#check Shunt.lipschitz
#check Shunt.blend_nn
#check Shunt.continuous_blend
#check Shunt.patch_middle
#check Shunt.patch_nn
#check Shunt.patch_mono
#check Shunt.shift_eq
#check Shunt.ratio_pos
#check Shunt.shift_pos
#check Shunt.shift_zero
#check Shunt.patch_lt
#check Shunt.patch_eq
#check Shunt.match_symm
#check Shunt.forced_ne
#check Shunt.blend_patch
#check Shunt.mixed_interval
#check Shunt.forced_iff
#check Shunt.attain_mask
#check Shunt.star_voltage
#check Shunt.star_base
#check Shunt.star_response
#check Shunt.star_match
#check Shunt.star_sign
#check Shunt.star_distinct
#check Shunt.star_forced
#check Shunt.duo_patch
#check Shunt.duo_exact
#check Shunt.forced_mem
#check Shunt.mismatch_mem
#check Shunt.forced_subset
#check Shunt.attain_distance
#check Shunt.separated_of_coverage
#check Shunt.universal_distance
#check Shunt.pair_distance
#check Shunt.confusable_iff
#check Shunt.correction_distance
#check Shunt.two_eq
#check Shunt.two_self
#check Shunt.count_half
#check Shunt.count_all
#check Shunt.count_formula
#check Shunt.total_bounds
#check Shunt.count_arithmetic
#check Shunt.all_pairs_coverage
#check Shunt.universal_correction
#check Shunt.pair_correction
#check Shunt.no_leak
#check Shunt.complete_radius
#check Shunt.five_taps
#check Shunt.Net.ext
#check Shunt.Net.ext_iff

#print axioms Shunt.Net
#print axioms Shunt.nodal
#print axioms Shunt.solve
#print axioms Shunt.voltage
#print axioms Shunt.response
#print axioms Shunt.pulse
#print axioms Shunt.green
#print axioms Shunt.base
#print axioms Shunt.kernel
#print axioms Shunt.flow
#print axioms Shunt.contrast
#print axioms Shunt.ratioGap
#print axioms Shunt.shift
#print axioms Shunt.Binary
#print axioms Shunt.pair
#print axioms Shunt.SparseMatch
#print axioms Shunt.Match
#print axioms Shunt.blend
#print axioms Shunt.Patch
#print axioms Shunt.Hit
#print axioms Shunt.Forced
#print axioms Shunt.middle
#print axioms Shunt.arm
#print axioms Shunt.loss
#print axioms Shunt.direct
#print axioms Shunt.star
#print axioms Shunt.level
#print axioms Shunt.armCurrent
#print axioms Shunt.plus
#print axioms Shunt.duo
#print axioms Shunt.forcedRows
#print axioms Shunt.mismatches
#print axioms Shunt.word
#print axioms Shunt.Meets
#print axioms Shunt.Coverage
#print axioms Shunt.Separated
#print axioms Shunt.Confusable
#print axioms Shunt.Corrects
#print axioms Shunt.Pairs
#print axioms Shunt.allPairs
#print axioms Shunt.mark
#print axioms Shunt.total
#print axioms Shunt.two
#print axioms Shunt.nodal_apply
#print axioms Shunt.maximum_principle
#print axioms Shunt.nodal_injective
#print axioms Shunt.nodal_surjective
#print axioms Shunt.solve_spec
#print axioms Shunt.volt_eq
#print axioms Shunt.volt_bounds
#print axioms Shunt.reciprocity
#print axioms Shunt.response_diff
#print axioms Shunt.base_pos
#print axioms Shunt.flow_pos
#print axioms Shunt.flow_sum
#print axioms Shunt.green_eq
#print axioms Shunt.green_action
#print axioms Shunt.green_symm
#print axioms Shunt.kernel_symm
#print axioms Shunt.green_voltage
#print axioms Shunt.kernel_flow
#print axioms Shunt.contrast_eq
#print axioms Shunt.binary_nn
#print axioms Shunt.pair_binary
#print axioms Shunt.binary_contrast
#print axioms Shunt.contrast_pos
#print axioms Shunt.pair_rule
#print axioms Shunt.sparse_symm
#print axioms Shunt.diag_rule
#print axioms Shunt.entry_rule
#print axioms Shunt.match_of_sparse
#print axioms Shunt.match_diff
#print axioms Shunt.binary_iff
#print axioms Shunt.match_iff
#print axioms Shunt.recover_green
#print axioms Shunt.recover_nodal
#print axioms Shunt.recover_edge
#print axioms Shunt.recover
#print axioms Shunt.lipschitz
#print axioms Shunt.blend_nn
#print axioms Shunt.continuous_blend
#print axioms Shunt.patch_middle
#print axioms Shunt.patch_nn
#print axioms Shunt.patch_mono
#print axioms Shunt.shift_eq
#print axioms Shunt.ratio_pos
#print axioms Shunt.shift_pos
#print axioms Shunt.shift_zero
#print axioms Shunt.patch_lt
#print axioms Shunt.patch_eq
#print axioms Shunt.match_symm
#print axioms Shunt.forced_ne
#print axioms Shunt.blend_patch
#print axioms Shunt.mixed_interval
#print axioms Shunt.forced_iff
#print axioms Shunt.attain_mask
#print axioms Shunt.star_voltage
#print axioms Shunt.star_base
#print axioms Shunt.star_response
#print axioms Shunt.star_match
#print axioms Shunt.star_sign
#print axioms Shunt.star_distinct
#print axioms Shunt.star_forced
#print axioms Shunt.duo_patch
#print axioms Shunt.duo_exact
#print axioms Shunt.forced_mem
#print axioms Shunt.mismatch_mem
#print axioms Shunt.forced_subset
#print axioms Shunt.attain_distance
#print axioms Shunt.separated_of_coverage
#print axioms Shunt.universal_distance
#print axioms Shunt.pair_distance
#print axioms Shunt.confusable_iff
#print axioms Shunt.correction_distance
#print axioms Shunt.two_eq
#print axioms Shunt.two_self
#print axioms Shunt.count_half
#print axioms Shunt.count_all
#print axioms Shunt.count_formula
#print axioms Shunt.total_bounds
#print axioms Shunt.count_arithmetic
#print axioms Shunt.all_pairs_coverage
#print axioms Shunt.universal_correction
#print axioms Shunt.pair_correction
#print axioms Shunt.no_leak
#print axioms Shunt.complete_radius
#print axioms Shunt.five_taps
#print axioms Shunt.Net.ext
#print axioms Shunt.Net.ext_iff
