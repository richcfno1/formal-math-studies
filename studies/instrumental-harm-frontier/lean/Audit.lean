import Main

/-! Print definitions, check each theorem and audit all named declarations across the study. -/

#print IV.Level
#print IV.Marg
#print IV.Tab
#print IV.total
#print IV.pre
#print IV.post
#print IV.row
#print IV.col
#print IV.trans
#print IV.Nonneg
#print IV.Rule
#print IV.ValidRule
#print IV.rev
#print IV.edge
#print IV.loss
#print IV.peak
#print IV.block
#print IV.portion
#print IV.rotate
#print IV.early
#print IV.late
#print IV.Part
#print IV.Data
#print IV.Valid
#print IV.Law
#print IV.Fits
#print IV.cost
#print IV.Data.flip
#print IV.Law.flip
#print IV.Data.u
#print IV.Data.v
#print IV.extreme
#print IV.Mask
#print IV.pick
#print IV.shift
#print IV.Data.X
#print IV.Data.Y
#print IV.Data.E
#print IV.Data.G
#print IV.leftOffset
#print IV.rightOffset
#print IV.line
#print IV.intercept
#print IV.envelope
#print IV.frontier
#print IV.Cell
#print IV.Window
#print IV.Clause
#print IV.Sat
#print IV.Mon
#print IV.Step
#print IV.elim
#print IV.bound
#print IV.windows
#print IV.slope
#print IV.contrasts
#print IV.Rows
#print IV.system
#print IV.lower
#print IV.upper
#print IV.blend
#print IV.combine
#print IV.pair
#print IV.mix
#print IV.restrict
#print IV.share
#print IV.floorF
#print IV.ceilF
#print IV.compatible
#print IV.fixed
#print IV.gain
#print IV.clip
#print IV.atom
#print IV.binary
#print IV.corner

#check IV.edge_le
#check IV.edge_spec
#check IV.rev_spec
#check IV.ValidRule.reverse
#check IV.rev_rev
#check IV.cap_spec
#check IV.total_nn
#check IV.pre_zero
#check IV.pre_full
#check IV.pre_step
#check IV.pre_mono
#check IV.pre_nn
#check IV.pre_le
#check IV.pre_sub
#check IV.total_sub
#check IV.post_sub
#check IV.post_nn
#check IV.pre_comp
#check IV.post_comp
#check IV.total_comp
#check IV.telescope
#check IV.sum_step
#check IV.trans_row
#check IV.trans_col
#check IV.total_row
#check IV.row_nn
#check IV.col_nn
#check IV.pre_col
#check IV.loss_nn
#check IV.loss_le
#check IV.loss_flip
#check IV.cut_le
#check IV.le_peak
#check IV.peak_le
#check IV.peak_eq
#check IV.block_symm
#check IV.block_zero
#check IV.block_nn
#check IV.portion_nn
#check IV.portion_row
#check IV.portion_col
#check IV.rotate_row
#check IV.block_slide
#check IV.rotate_col
#check IV.portion_total
#check IV.rotate_cost
#check IV.transport_iff
#check IV.Part.nn
#check IV.Part.le
#check IV.Part.rem
#check IV.pre_add
#check IV.total_add
#check IV.post_add
#check IV.early_pre
#check IV.early_total
#check IV.early_mono
#check IV.early_part
#check IV.late_total
#check IV.late_part
#check IV.late_pre
#check IV.early_post
#check IV.lower_pre
#check IV.lower_post
#check IV.attain_pre
#check IV.attain_post
#check IV.Valid.flip
#check IV.Fits.flip
#check IV.Valid.u
#check IV.Valid.v
#check IV.Fits.mass
#check IV.Fits.N
#check IV.Fits.A
#check IV.Fits.cost_nn
#check IV.Fits.cost_flip
#check IV.never_le
#check IV.always_le
#check IV.extreme_nn
#check IV.extreme_row
#check IV.never_attain
#check IV.always_attain
#check IV.pick_add
#check IV.pick_le
#check IV.pick_eq
#check IV.shift_bound
#check IV.shift_attain
#check IV.envelope_lower
#check IV.envelope_upper
#check IV.window_iff
#check IV.Fits.cell
#check IV.Fits.lower
#check IV.Cell.lift
#check IV.frontier_iff
#check IV.scalar_feasible
#check IV.Mon.afterElim
#check IV.elim_iff
#check IV.bound_iff
#check IV.projection_iff
#check IV.windows_iff
#check IV.slope_eq
#check IV.contrasts_iff
#check IV.system_iff
#check IV.mon_system
#check IV.threshold
#check IV.attain_lower
#check IV.attain_upper
#check IV.Fits.bounds
#check IV.blend_le
#check IV.blend_ge
#check IV.blend_exists
#check IV.blend_total
#check IV.blend_pre
#check IV.combine_sub
#check IV.pair_nn
#check IV.pair_row
#check IV.pair_col
#check IV.pair_loss
#check IV.mix_share
#check IV.mix_cost
#check IV.Valid.rewindow
#check IV.Fits.rewindow
#check IV.mix_fits
#check IV.gain_valid
#check IV.gain_event
#check IV.Fits.range
#check IV.share_iff
#check IV.compatibility_iff
#check IV.identified
#check IV.fixed_iff
#check IV.slope_bounds
#check IV.shift_estimate
#check IV.frontier_estimate
#check IV.move_mass
#check IV.fixed_attain
#check IV.fixed_compare
#check IV.fixed_lipschitz
#check IV.fixed_convex
#check IV.clip_between
#check IV.phase
#check IV.atom_total
#check IV.atom_sub
#check IV.atom_nn
#check IV.binary_valid
#check IV.corner_col
#check IV.corner_cost
#check IV.binary_fit
#check IV.binary_cut
#check IV.binary_example

#print axioms IV.Level
#print axioms IV.Marg
#print axioms IV.Tab
#print axioms IV.total
#print axioms IV.pre
#print axioms IV.post
#print axioms IV.row
#print axioms IV.col
#print axioms IV.trans
#print axioms IV.Nonneg
#print axioms IV.Rule
#print axioms IV.ValidRule
#print axioms IV.rev
#print axioms IV.edge
#print axioms IV.edge_le
#print axioms IV.edge_spec
#print axioms IV.rev_spec
#print axioms IV.ValidRule.reverse
#print axioms IV.rev_rev
#print axioms IV.cap_spec
#print axioms IV.loss
#print axioms IV.total_nn
#print axioms IV.pre_zero
#print axioms IV.pre_full
#print axioms IV.pre_step
#print axioms IV.pre_mono
#print axioms IV.pre_nn
#print axioms IV.pre_le
#print axioms IV.pre_sub
#print axioms IV.total_sub
#print axioms IV.post_sub
#print axioms IV.post_nn
#print axioms IV.pre_comp
#print axioms IV.post_comp
#print axioms IV.total_comp
#print axioms IV.telescope
#print axioms IV.sum_step
#print axioms IV.trans_row
#print axioms IV.trans_col
#print axioms IV.total_row
#print axioms IV.row_nn
#print axioms IV.col_nn
#print axioms IV.pre_col
#print axioms IV.loss_nn
#print axioms IV.loss_le
#print axioms IV.loss_flip
#print axioms IV.cut_le
#print axioms IV.peak
#print axioms IV.le_peak
#print axioms IV.peak_le
#print axioms IV.peak_eq
#print axioms IV.block
#print axioms IV.block_symm
#print axioms IV.block_zero
#print axioms IV.block_nn
#print axioms IV.portion
#print axioms IV.rotate
#print axioms IV.portion_nn
#print axioms IV.portion_row
#print axioms IV.portion_col
#print axioms IV.rotate_row
#print axioms IV.block_slide
#print axioms IV.rotate_col
#print axioms IV.portion_total
#print axioms IV.rotate_cost
#print axioms IV.transport_iff
#print axioms IV.early
#print axioms IV.late
#print axioms IV.Part
#print axioms IV.Part.nn
#print axioms IV.Part.le
#print axioms IV.Part.rem
#print axioms IV.pre_add
#print axioms IV.total_add
#print axioms IV.post_add
#print axioms IV.early_pre
#print axioms IV.early_total
#print axioms IV.early_mono
#print axioms IV.early_part
#print axioms IV.late_total
#print axioms IV.late_part
#print axioms IV.late_pre
#print axioms IV.early_post
#print axioms IV.lower_pre
#print axioms IV.lower_post
#print axioms IV.attain_pre
#print axioms IV.attain_post
#print axioms IV.Data
#print axioms IV.Valid
#print axioms IV.Law
#print axioms IV.Fits
#print axioms IV.cost
#print axioms IV.Data.flip
#print axioms IV.Law.flip
#print axioms IV.Data.u
#print axioms IV.Data.v
#print axioms IV.Valid.flip
#print axioms IV.Fits.flip
#print axioms IV.Valid.u
#print axioms IV.Valid.v
#print axioms IV.Fits.mass
#print axioms IV.Fits.N
#print axioms IV.Fits.A
#print axioms IV.Fits.cost_nn
#print axioms IV.Fits.cost_flip
#print axioms IV.never_le
#print axioms IV.always_le
#print axioms IV.extreme
#print axioms IV.extreme_nn
#print axioms IV.extreme_row
#print axioms IV.never_attain
#print axioms IV.always_attain
#print axioms IV.Mask
#print axioms IV.pick
#print axioms IV.shift
#print axioms IV.pick_add
#print axioms IV.pick_le
#print axioms IV.pick_eq
#print axioms IV.Data.X
#print axioms IV.Data.Y
#print axioms IV.Data.E
#print axioms IV.Data.G
#print axioms IV.leftOffset
#print axioms IV.rightOffset
#print axioms IV.line
#print axioms IV.intercept
#print axioms IV.envelope
#print axioms IV.frontier
#print axioms IV.shift_bound
#print axioms IV.shift_attain
#print axioms IV.envelope_lower
#print axioms IV.envelope_upper
#print axioms IV.Cell
#print axioms IV.Window
#print axioms IV.window_iff
#print axioms IV.Fits.cell
#print axioms IV.Fits.lower
#print axioms IV.Cell.lift
#print axioms IV.frontier_iff
#print axioms IV.scalar_feasible
#print axioms IV.Clause
#print axioms IV.Sat
#print axioms IV.Mon
#print axioms IV.Step
#print axioms IV.elim
#print axioms IV.Mon.afterElim
#print axioms IV.elim_iff
#print axioms IV.bound
#print axioms IV.bound_iff
#print axioms IV.projection_iff
#print axioms IV.windows
#print axioms IV.slope
#print axioms IV.contrasts
#print axioms IV.Rows
#print axioms IV.system
#print axioms IV.lower
#print axioms IV.upper
#print axioms IV.windows_iff
#print axioms IV.slope_eq
#print axioms IV.contrasts_iff
#print axioms IV.system_iff
#print axioms IV.mon_system
#print axioms IV.threshold
#print axioms IV.attain_lower
#print axioms IV.attain_upper
#print axioms IV.Fits.bounds
#print axioms IV.blend
#print axioms IV.combine
#print axioms IV.pair
#print axioms IV.mix
#print axioms IV.restrict
#print axioms IV.share
#print axioms IV.blend_le
#print axioms IV.blend_ge
#print axioms IV.blend_exists
#print axioms IV.blend_total
#print axioms IV.blend_pre
#print axioms IV.combine_sub
#print axioms IV.pair_nn
#print axioms IV.pair_row
#print axioms IV.pair_col
#print axioms IV.pair_loss
#print axioms IV.mix_share
#print axioms IV.mix_cost
#print axioms IV.Valid.rewindow
#print axioms IV.Fits.rewindow
#print axioms IV.mix_fits
#print axioms IV.floorF
#print axioms IV.ceilF
#print axioms IV.compatible
#print axioms IV.fixed
#print axioms IV.gain
#print axioms IV.gain_valid
#print axioms IV.gain_event
#print axioms IV.Fits.range
#print axioms IV.share_iff
#print axioms IV.compatibility_iff
#print axioms IV.identified
#print axioms IV.fixed_iff
#print axioms IV.slope_bounds
#print axioms IV.shift_estimate
#print axioms IV.frontier_estimate
#print axioms IV.move_mass
#print axioms IV.fixed_attain
#print axioms IV.fixed_compare
#print axioms IV.fixed_lipschitz
#print axioms IV.fixed_convex
#print axioms IV.clip
#print axioms IV.clip_between
#print axioms IV.phase
#print axioms IV.atom
#print axioms IV.binary
#print axioms IV.corner
#print axioms IV.atom_total
#print axioms IV.atom_sub
#print axioms IV.atom_nn
#print axioms IV.binary_valid
#print axioms IV.corner_col
#print axioms IV.corner_cost
#print axioms IV.binary_fit
#print axioms IV.binary_cut
#print axioms IV.binary_example
