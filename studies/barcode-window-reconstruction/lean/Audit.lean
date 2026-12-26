import Main

#print BarWindow.Table
#print BarWindow.Cut
#print BarWindow.Barcode
#print BarWindow.row
#print BarWindow.ranks
#print BarWindow.starts
#print BarWindow.decode
#print BarWindow.Shape
#print BarWindow.Line
#print BarWindow.Rules
#print BarWindow.Boundary
#print BarWindow.Contractions
#print BarWindow.propagate
#print BarWindow.spine
#print BarWindow.joint
#print BarWindow.cone
#print BarWindow.extend
#print BarWindow.Fits
#print BarWindow.lo
#print BarWindow.hi
#print BarWindow.bottom
#print BarWindow.top
#print BarWindow.erode
#print BarWindow.tail
#print BarWindow.base
#print BarWindow.edge
#print BarWindow.patch
#print BarWindow.Matches
#print BarWindow.Completion
#print BarWindow.Fibre
#print BarWindow.Local
#print BarWindow.lower
#print BarWindow.upper
#print BarWindow.toward
#print BarWindow.centre
#print BarWindow.Near
#print BarWindow.Covers
#print BarWindow.CloseStrip
#print BarWindow.loss
#print BarWindow.flat
#print BarWindow.raiseFloor

#check BarWindow.rank_sum
#check BarWindow.row_step
#check BarWindow.starts_ranks
#check BarWindow.recover
#check BarWindow.ranks_cut
#check BarWindow.starts_cut
#check BarWindow.decode_cut
#check BarWindow.row_decode
#check BarWindow.reconstruct
#check BarWindow.shape_ranks
#check BarWindow.decode_valid
#check BarWindow.rank_iff
#check BarWindow.boundary_shape
#check BarWindow.propagated_joint
#check BarWindow.propagated_shape
#check BarWindow.propagated_cut
#check BarWindow.row_drop
#check BarWindow.extend_le
#check BarWindow.extend_witness
#check BarWindow.extend_exact
#check BarWindow.extend_rules
#check BarWindow.extend_reconstruct
#check BarWindow.low_rules
#check BarWindow.high_rules
#check BarWindow.extremes
#check BarWindow.least_fit
#check BarWindow.greatest_fit
#check BarWindow.fits_boundary
#check BarWindow.low_step
#check BarWindow.high_step
#check BarWindow.low_last
#check BarWindow.end_bounds
#check BarWindow.front_bounds
#check BarWindow.sandwich
#check BarWindow.erode_fit
#check BarWindow.erode_add
#check BarWindow.fibre_iff
#check BarWindow.lift_completion
#check BarWindow.necessary
#check BarWindow.local_boundary
#check BarWindow.tail_fits
#check BarWindow.tail_cut
#check BarWindow.fits_cut
#check BarWindow.patch_eq
#check BarWindow.patch_matches
#check BarWindow.patch_back
#check BarWindow.glue
#check BarWindow.representations
#check BarWindow.extremal
#check BarWindow.feasible
#check BarWindow.bounds
#check BarWindow.descend
#check BarWindow.least_ball
#check BarWindow.path_realized
#check BarWindow.attainable
#check BarWindow.covers_iff
#check BarWindow.minimax
#check BarWindow.least_centre
#check BarWindow.loss_succ
#check BarWindow.high_stable
#check BarWindow.low_stable
#check BarWindow.stable
#check BarWindow.flat_local
#check BarWindow.flat_low
#check BarWindow.sharp
#check BarWindow.identifiable
#check BarWindow.geodesic
#check BarWindow.asymmetry

#print axioms BarWindow.Table
#print axioms BarWindow.Cut
#print axioms BarWindow.Barcode
#print axioms BarWindow.row
#print axioms BarWindow.ranks
#print axioms BarWindow.starts
#print axioms BarWindow.decode
#print axioms BarWindow.Shape
#print axioms BarWindow.rank_sum
#print axioms BarWindow.row_step
#print axioms BarWindow.starts_ranks
#print axioms BarWindow.recover
#print axioms BarWindow.ranks_cut
#print axioms BarWindow.starts_cut
#print axioms BarWindow.decode_cut
#print axioms BarWindow.row_decode
#print axioms BarWindow.reconstruct
#print axioms BarWindow.shape_ranks
#print axioms BarWindow.decode_valid
#print axioms BarWindow.rank_iff
#print axioms BarWindow.Line
#print axioms BarWindow.Rules
#print axioms BarWindow.Boundary
#print axioms BarWindow.Contractions
#print axioms BarWindow.propagate
#print axioms BarWindow.spine
#print axioms BarWindow.joint
#print axioms BarWindow.boundary_shape
#print axioms BarWindow.propagated_joint
#print axioms BarWindow.propagated_shape
#print axioms BarWindow.propagated_cut
#print axioms BarWindow.row_drop
#print axioms BarWindow.cone
#print axioms BarWindow.extend
#print axioms BarWindow.extend_le
#print axioms BarWindow.extend_witness
#print axioms BarWindow.extend_exact
#print axioms BarWindow.extend_rules
#print axioms BarWindow.extend_reconstruct
#print axioms BarWindow.Fits
#print axioms BarWindow.lo
#print axioms BarWindow.hi
#print axioms BarWindow.bottom
#print axioms BarWindow.top
#print axioms BarWindow.erode
#print axioms BarWindow.low_rules
#print axioms BarWindow.high_rules
#print axioms BarWindow.extremes
#print axioms BarWindow.least_fit
#print axioms BarWindow.greatest_fit
#print axioms BarWindow.fits_boundary
#print axioms BarWindow.low_step
#print axioms BarWindow.high_step
#print axioms BarWindow.low_last
#print axioms BarWindow.end_bounds
#print axioms BarWindow.front_bounds
#print axioms BarWindow.sandwich
#print axioms BarWindow.erode_fit
#print axioms BarWindow.erode_add
#print axioms BarWindow.tail
#print axioms BarWindow.base
#print axioms BarWindow.edge
#print axioms BarWindow.patch
#print axioms BarWindow.Matches
#print axioms BarWindow.Completion
#print axioms BarWindow.Fibre
#print axioms BarWindow.Local
#print axioms BarWindow.fibre_iff
#print axioms BarWindow.lift_completion
#print axioms BarWindow.necessary
#print axioms BarWindow.local_boundary
#print axioms BarWindow.tail_fits
#print axioms BarWindow.tail_cut
#print axioms BarWindow.fits_cut
#print axioms BarWindow.patch_eq
#print axioms BarWindow.patch_matches
#print axioms BarWindow.patch_back
#print axioms BarWindow.glue
#print axioms BarWindow.representations
#print axioms BarWindow.lower
#print axioms BarWindow.upper
#print axioms BarWindow.toward
#print axioms BarWindow.centre
#print axioms BarWindow.Near
#print axioms BarWindow.Covers
#print axioms BarWindow.extremal
#print axioms BarWindow.feasible
#print axioms BarWindow.bounds
#print axioms BarWindow.descend
#print axioms BarWindow.least_ball
#print axioms BarWindow.path_realized
#print axioms BarWindow.attainable
#print axioms BarWindow.covers_iff
#print axioms BarWindow.minimax
#print axioms BarWindow.least_centre
#print axioms BarWindow.CloseStrip
#print axioms BarWindow.loss
#print axioms BarWindow.loss_succ
#print axioms BarWindow.high_stable
#print axioms BarWindow.low_stable
#print axioms BarWindow.stable
#print axioms BarWindow.flat
#print axioms BarWindow.flat_local
#print axioms BarWindow.flat_low
#print axioms BarWindow.sharp
#print axioms BarWindow.identifiable
#print axioms BarWindow.geodesic
#print axioms BarWindow.raiseFloor
#print axioms BarWindow.asymmetry
