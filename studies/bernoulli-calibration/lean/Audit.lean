import Main

/-! Definitions, theorem signatures and axiom inventory for every named declaration. -/

#print Risk.VectorR
#print Risk.Expect
#print Risk.Law
#print Risk.margin
#print Risk.hinge
#print Risk.calls
#print Risk.tail
#print Risk.atom
#print Risk.Realizes
#print Risk.Valid
#print Risk.dropCall
#print Risk.used
#print Risk.share
#print Risk.augment
#print Risk.Line
#print Risk.lineEq
#print Risk.value
#print Risk.slack
#print Risk.Fits
#print Risk.Boxed
#print Risk.upper
#print Risk.lower
#print Risk.cancel
#print Risk.project
#print Risk.peak
#print Risk.terminal
#print Risk.solve
#print Risk.Pass
#print Risk.Single
#print Risk.Directed
#print Risk.basis
#print Risk.cap
#print Risk.floorRow
#print Risk.spread
#print Risk.curvature
#print Risk.truncate
#print Risk.constraints
#print Risk.book
#print Risk.Feasible
#print Risk.Top
#print Risk.envelope
#print Risk.ceilingRows
#print Risk.ceiling
#print Risk.query
#print Risk.priceBook
#print Risk.Static
#print Risk.ask
#print Risk.quote
#print Risk.digital
#print Risk.mass
#print Risk.slope
#print Risk.coef
#print Risk.Strong
#print Risk.payoff
#print Risk.half
#print Risk.room
#print Risk.Small
#print Risk.bump
#print Risk.Bound
#print Risk.Safe
#print Risk.capRows
#print Risk.base
#print Risk.twin
#print Risk.ideal
#print Risk.interior
#print Risk.affine
#print Risk.GoodPayoff
#print Risk.SafePayoff
#print Risk.Selected
#print Risk.payout
#print Risk.expense
#print Risk.expectedShortfall
#print Risk.selectedAt
#print Risk.ShortfallValue
#print Risk.Calibrated
#print Risk.square
#print Risk.three

#check Risk.Law.congr
#check Risk.Law.add
#check Risk.Law.mul
#check Risk.Law.const
#check Risk.Law.sum
#check Risk.Law.mono
#check Risk.hinge_tail
#check Risk.Law.tail
#check Risk.Law.atom
#check Risk.Law.count
#check Risk.hinge_zero
#check Risk.hinge_end
#check Risk.Law.valid
#check Risk.Valid.nonneg
#check Risk.Valid.bound
#check Risk.Valid.rest
#check Risk.Valid.first
#check Risk.drop_zero
#check Risk.drop_eq
#check Risk.share_eq
#check Risk.share_nn
#check Risk.share_le
#check Risk.share_fits
#check Risk.Valid.drop
#check Risk.Law.augment_law
#check Risk.Law.augment_margin
#check Risk.Law.augment_tail
#check Risk.restore_call
#check Risk.realize
#check Risk.realization_iff
#check Risk.slack_succ
#check Risk.slack_cancel
#check Risk.value_eq
#check Risk.slack_set
#check Risk.Boxed.upper_ne
#check Risk.Boxed.project
#check Risk.Fits.project
#check Risk.Fits.zero
#check Risk.Fits.pair
#check Risk.peak_spec
#check Risk.extend
#check Risk.Fits.pass
#check Risk.solve_fits
#check Risk.pass_iff
#check Risk.Single.rest
#check Risk.cancel_sign
#check Risk.Directed.project
#check Risk.peak_bound
#check Risk.greatest
#check Risk.value_basis
#check Risk.value_add
#check Risk.value_sub
#check Risk.value_mul
#check Risk.cap_iff
#check Risk.floor_iff
#check Risk.spread_iff
#check Risk.curvature_iff
#check Risk.Fits.union
#check Risk.Fits.truncate
#check Risk.boxed_book
#check Risk.Valid.fits
#check Risk.valid_of_fits
#check Risk.truncated_valid
#check Risk.cap_single
#check Risk.floor_single
#check Risk.spread_single
#check Risk.curvature_single
#check Risk.directed_book
#check Risk.Feasible.valid
#check Risk.Feasible.book_fits
#check Risk.Feasible.pass
#check Risk.attain
#check Risk.feasible_iff
#check Risk.universal
#check Risk.top_unique
#check Risk.ceiling_exists
#check Risk.ceiling_spec
#check Risk.Pass.bound
#check Risk.Pass.until
#check Risk.parametric_top
#check Risk.ask_iff
#check Risk.price_iff
#check Risk.Valid.valueBound
#check Risk.ask_rows
#check Risk.price_upper
#check Risk.price_pass
#check Risk.exact_price
#check Risk.query_top
#check Risk.digital_tail
#check Risk.mass_atom
#check Risk.digital_single
#check Risk.mass_single
#check Risk.hinge_up
#check Risk.coef_sum
#check Risk.replicate
#check Risk.Law.replicate
#check Risk.Law.convex_le
#check Risk.hinge_convex
#check Risk.order_iff
#check Risk.stability
#check Risk.room_end
#check Risk.room_mean
#check Risk.room_slope
#check Risk.room_box
#check Risk.sum_half
#check Risk.room_valid
#check Risk.slack_size
#check Risk.bump_valid
#check Risk.bounded_iff
#check Risk.safe_of_single
#check Risk.value_step
#check Risk.bump_step
#check Risk.twin_max
#check Risk.unsafe_pair
#check Risk.safe_iff
#check Risk.ideal_attained
#check Risk.ideal_bound
#check Risk.greatest_test
#check Risk.realization_price
#check Risk.payoff_bound_iff
#check Risk.payoff_safe_iff
#check Risk.integer_expense
#check Risk.weak_duality
#check Risk.pivot
#check Risk.tie_fraction
#check Risk.saddle
#check Risk.es_exists
#check Risk.es_mono
#check Risk.Calibrated.feasible
#check Risk.simultaneous
#check Risk.square_curvature
#check Risk.square_strong
#check Risk.value_bump
#check Risk.sharp_stability
#check Risk.no_variation_improvement
#check Risk.three_realize
#check Risk.competing_caps
#check Risk.compatible_caps

#print axioms Risk.VectorR
#print axioms Risk.Expect
#print axioms Risk.Law
#print axioms Risk.margin
#print axioms Risk.hinge
#print axioms Risk.calls
#print axioms Risk.tail
#print axioms Risk.atom
#print axioms Risk.Realizes
#print axioms Risk.Valid
#print axioms Risk.dropCall
#print axioms Risk.used
#print axioms Risk.share
#print axioms Risk.augment
#print axioms Risk.Line
#print axioms Risk.lineEq
#print axioms Risk.value
#print axioms Risk.slack
#print axioms Risk.Fits
#print axioms Risk.Boxed
#print axioms Risk.upper
#print axioms Risk.lower
#print axioms Risk.cancel
#print axioms Risk.project
#print axioms Risk.peak
#print axioms Risk.terminal
#print axioms Risk.solve
#print axioms Risk.Pass
#print axioms Risk.Single
#print axioms Risk.Directed
#print axioms Risk.basis
#print axioms Risk.cap
#print axioms Risk.floorRow
#print axioms Risk.spread
#print axioms Risk.curvature
#print axioms Risk.truncate
#print axioms Risk.constraints
#print axioms Risk.book
#print axioms Risk.Feasible
#print axioms Risk.Top
#print axioms Risk.envelope
#print axioms Risk.ceilingRows
#print axioms Risk.ceiling
#print axioms Risk.query
#print axioms Risk.priceBook
#print axioms Risk.Static
#print axioms Risk.ask
#print axioms Risk.quote
#print axioms Risk.digital
#print axioms Risk.mass
#print axioms Risk.slope
#print axioms Risk.coef
#print axioms Risk.Strong
#print axioms Risk.payoff
#print axioms Risk.half
#print axioms Risk.room
#print axioms Risk.Small
#print axioms Risk.bump
#print axioms Risk.Bound
#print axioms Risk.Safe
#print axioms Risk.capRows
#print axioms Risk.base
#print axioms Risk.twin
#print axioms Risk.ideal
#print axioms Risk.interior
#print axioms Risk.affine
#print axioms Risk.GoodPayoff
#print axioms Risk.SafePayoff
#print axioms Risk.Selected
#print axioms Risk.payout
#print axioms Risk.expense
#print axioms Risk.expectedShortfall
#print axioms Risk.selectedAt
#print axioms Risk.ShortfallValue
#print axioms Risk.Calibrated
#print axioms Risk.square
#print axioms Risk.three
#print axioms Risk.Law.congr
#print axioms Risk.Law.add
#print axioms Risk.Law.mul
#print axioms Risk.Law.const
#print axioms Risk.Law.sum
#print axioms Risk.Law.mono
#print axioms Risk.hinge_tail
#print axioms Risk.Law.tail
#print axioms Risk.Law.atom
#print axioms Risk.Law.count
#print axioms Risk.hinge_zero
#print axioms Risk.hinge_end
#print axioms Risk.Law.valid
#print axioms Risk.Valid.nonneg
#print axioms Risk.Valid.bound
#print axioms Risk.Valid.rest
#print axioms Risk.Valid.first
#print axioms Risk.drop_zero
#print axioms Risk.drop_eq
#print axioms Risk.share_eq
#print axioms Risk.share_nn
#print axioms Risk.share_le
#print axioms Risk.share_fits
#print axioms Risk.Valid.drop
#print axioms Risk.Law.augment_law
#print axioms Risk.Law.augment_margin
#print axioms Risk.Law.augment_tail
#print axioms Risk.restore_call
#print axioms Risk.realize
#print axioms Risk.realization_iff
#print axioms Risk.slack_succ
#print axioms Risk.slack_cancel
#print axioms Risk.value_eq
#print axioms Risk.slack_set
#print axioms Risk.Boxed.upper_ne
#print axioms Risk.Boxed.project
#print axioms Risk.Fits.project
#print axioms Risk.Fits.zero
#print axioms Risk.Fits.pair
#print axioms Risk.peak_spec
#print axioms Risk.extend
#print axioms Risk.Fits.pass
#print axioms Risk.solve_fits
#print axioms Risk.pass_iff
#print axioms Risk.Single.rest
#print axioms Risk.cancel_sign
#print axioms Risk.Directed.project
#print axioms Risk.peak_bound
#print axioms Risk.greatest
#print axioms Risk.value_basis
#print axioms Risk.value_add
#print axioms Risk.value_sub
#print axioms Risk.value_mul
#print axioms Risk.cap_iff
#print axioms Risk.floor_iff
#print axioms Risk.spread_iff
#print axioms Risk.curvature_iff
#print axioms Risk.Fits.union
#print axioms Risk.Fits.truncate
#print axioms Risk.boxed_book
#print axioms Risk.Valid.fits
#print axioms Risk.valid_of_fits
#print axioms Risk.truncated_valid
#print axioms Risk.cap_single
#print axioms Risk.floor_single
#print axioms Risk.spread_single
#print axioms Risk.curvature_single
#print axioms Risk.directed_book
#print axioms Risk.Feasible.valid
#print axioms Risk.Feasible.book_fits
#print axioms Risk.Feasible.pass
#print axioms Risk.attain
#print axioms Risk.feasible_iff
#print axioms Risk.universal
#print axioms Risk.top_unique
#print axioms Risk.ceiling_exists
#print axioms Risk.ceiling_spec
#print axioms Risk.Pass.bound
#print axioms Risk.Pass.until
#print axioms Risk.parametric_top
#print axioms Risk.ask_iff
#print axioms Risk.price_iff
#print axioms Risk.Valid.valueBound
#print axioms Risk.ask_rows
#print axioms Risk.price_upper
#print axioms Risk.price_pass
#print axioms Risk.exact_price
#print axioms Risk.query_top
#print axioms Risk.digital_tail
#print axioms Risk.mass_atom
#print axioms Risk.digital_single
#print axioms Risk.mass_single
#print axioms Risk.hinge_up
#print axioms Risk.coef_sum
#print axioms Risk.replicate
#print axioms Risk.Law.replicate
#print axioms Risk.Law.convex_le
#print axioms Risk.hinge_convex
#print axioms Risk.order_iff
#print axioms Risk.stability
#print axioms Risk.room_end
#print axioms Risk.room_mean
#print axioms Risk.room_slope
#print axioms Risk.room_box
#print axioms Risk.sum_half
#print axioms Risk.room_valid
#print axioms Risk.slack_size
#print axioms Risk.bump_valid
#print axioms Risk.bounded_iff
#print axioms Risk.safe_of_single
#print axioms Risk.value_step
#print axioms Risk.bump_step
#print axioms Risk.twin_max
#print axioms Risk.unsafe_pair
#print axioms Risk.safe_iff
#print axioms Risk.ideal_attained
#print axioms Risk.ideal_bound
#print axioms Risk.greatest_test
#print axioms Risk.realization_price
#print axioms Risk.payoff_bound_iff
#print axioms Risk.payoff_safe_iff
#print axioms Risk.integer_expense
#print axioms Risk.weak_duality
#print axioms Risk.pivot
#print axioms Risk.tie_fraction
#print axioms Risk.saddle
#print axioms Risk.es_exists
#print axioms Risk.es_mono
#print axioms Risk.Calibrated.feasible
#print axioms Risk.simultaneous
#print axioms Risk.square_curvature
#print axioms Risk.square_strong
#print axioms Risk.value_bump
#print axioms Risk.sharp_stability
#print axioms Risk.no_variation_improvement
#print axioms Risk.three_realize
#print axioms Risk.competing_caps
#print axioms Risk.compatible_caps
