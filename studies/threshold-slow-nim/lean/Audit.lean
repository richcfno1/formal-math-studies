import Main

/-! Core definitions, headline statements and dependencies of all proofs. -/

#print Threshold.Board
#print Threshold.Drop
#print Threshold.Move
#print Threshold.tall
#print Threshold.clip
#print Threshold.cap
#print Threshold.Fits
#print Threshold.search
#print Threshold.rank
#print Threshold.Path
#print Threshold.Arena
#print Threshold.play
#print Threshold.Losing
#print Threshold.Kernel
#print Threshold.Clock
#print Threshold.Reduced
#print Threshold.prune
#print Threshold.playable
#print Threshold.low
#print Threshold.high
#print Threshold.floorRank
#print Threshold.ceilRank
#print Threshold.Kind
#print Threshold.kind
#print Threshold.mark
#print Threshold.count
#print Threshold.Effect
#print Threshold.EqualRanks
#print Threshold.slack
#print Threshold.pivot
#print Threshold.remote
#print Threshold.height
#print Threshold.Finish
#print Threshold.odds
#print Threshold.residue
#print Threshold.Printed
#print Threshold.Triangle
#print Threshold.Accurate
#print Threshold.witness
#print Threshold.Policy
#print Threshold.limited
#print Threshold.Same
#print Threshold.Covers
#print Threshold.forcedBoard

#check Threshold.rank_iff
#check Threshold.path_iff
#check Threshold.prune_fixed
#check Threshold.project_iff
#check Threshold.unplayable
#check Threshold.losing_project
#check Threshold.losing_iff
#check Threshold.move_effect
#check Threshold.winning_sizes
#check Threshold.winning_speed
#check Threshold.clock_correct
#check Threshold.unique_clock
#check Threshold.prune_remote
#check Threshold.playable_clock
#check Threshold.grid
#check Threshold.grid_all
#check Threshold.printed_iff
#check Threshold.accurate_iff
#check Threshold.witness_failure
#check Threshold.residual
#check Threshold.delay_sizes
#check Threshold.same_iff
#check Threshold.indispensable
#check Threshold.static_iff
#check Threshold.five_stacks
#check Threshold.four_stacks
#check Threshold.reduction_matters

-- Capacity
#print axioms Threshold.Drop.length
#print axioms Threshold.Drop.mass
#print axioms Threshold.Drop.id
#print axioms Threshold.Move.smaller
#print axioms Threshold.cap_cons
#print axioms Threshold.cap_zero
#print axioms Threshold.cap_le
#print axioms Threshold.cap_succ
#print axioms Threshold.tall_le
#print axioms Threshold.cap_support
#print axioms Threshold.cap_full
#print axioms Threshold.cap_clip
#print axioms Threshold.Drop.bound
#print axioms Threshold.Drop.cap_le
#print axioms Threshold.cheap_drop
#print axioms Threshold.fits_zero
#print axioms Threshold.Fits.down
#print axioms Threshold.Fits.mono
#print axioms Threshold.Fits.bound
#print axioms Threshold.Fits.first
#print axioms Threshold.search_spec
#print axioms Threshold.fits_rank
#print axioms Threshold.rank_iff
#print axioms Threshold.rank_lt
#print axioms Threshold.rank_eq
#print axioms Threshold.rank_compare
#print axioms Threshold.Move.rank_lt
#print axioms Threshold.path_iff

-- Rules
#print axioms Threshold.Kernel.correct
#print axioms Threshold.Clock.unique
#print axioms Threshold.prune_length
#print axioms Threshold.prune_le
#print axioms Threshold.prune_reduced
#print axioms Threshold.reduced_rank
#print axioms Threshold.prune_fixed
#print axioms Threshold.prune_rank
#print axioms Threshold.clip_clip
#print axioms Threshold.Drop.copy
#print axioms Threshold.prune_congr
#print axioms Threshold.Move.transport
#print axioms Threshold.project_iff
#print axioms Threshold.losing_project

-- Halves
#print axioms Threshold.low_le_high
#print axioms Threshold.rank_order
#print axioms Threshold.Drop.interlace
#print axioms Threshold.Move.interlace
#print axioms Threshold.count_total
#print axioms Threshold.count_caps
#print axioms Threshold.Effect.skip
#print axioms Threshold.Effect.take
#print axioms Threshold.Drop.account
#print axioms Threshold.select

-- Solution
#print axioms Threshold.cut_data
#print axioms Threshold.equal_iff
#print axioms Threshold.move_test
#print axioms Threshold.move_effect
#print axioms Threshold.winning_size
#print axioms Threshold.move_to_equal
#print axioms Threshold.equal_kernel
#print axioms Threshold.losing_iff
#print axioms Threshold.winning_sizes
#print axioms Threshold.lift_low
#print axioms Threshold.delay_move
#print axioms Threshold.winning_speed
#print axioms Threshold.clock_correct

-- Playable
#print axioms Threshold.height_clip
#print axioms Threshold.Drop.height
#print axioms Threshold.Drop.insert
#print axioms Threshold.cap_insert
#print axioms Threshold.Fits.marked
#print axioms Threshold.Fits.focus
#print axioms Threshold.Finish.bounds
#print axioms Threshold.focused_finish
#print axioms Threshold.unplayable
#print axioms Threshold.cap_halves
#print axioms Threshold.floor_le_rank
#print axioms Threshold.half_rank_le
#print axioms Threshold.prune_floor
#print axioms Threshold.prune_outcome
#print axioms Threshold.prune_remote

-- Triangle
#print axioms Threshold.half_sums
#print axioms Threshold.same_parity
#print axioms Threshold.reduced_half_caps
#print axioms Threshold.reduced_equal
#print axioms Threshold.grid
#print axioms Threshold.grid_all
#print axioms Threshold.remote_grid
#print axioms Threshold.printed_iff
#print axioms Threshold.sum_bound
#print axioms Threshold.central_empty
#print axioms Threshold.witness_data
#print axioms Threshold.witness_failure
#print axioms Threshold.accurate_iff

-- Policies
#print axioms Threshold.residual
#print axioms Threshold.delay_sizes
#print axioms Threshold.not_losing
#print axioms Threshold.Covers.correct
#print axioms Threshold.same_iff
#print axioms Threshold.tall_repeat
#print axioms Threshold.cap_repeat
#print axioms Threshold.tall_append
#print axioms Threshold.cap_append
#print axioms Threshold.forced_size
#print axioms Threshold.indispensable
#print axioms Threshold.static_iff

-- Main
#print axioms Threshold.perm_cap
#print axioms Threshold.perm_rank
#print axioms Threshold.order_independent
#print axioms Threshold.playable_iff
#print axioms Threshold.playable_clock
#print axioms Threshold.unique_clock
#print axioms Threshold.five_stacks
#print axioms Threshold.four_stacks
#print axioms Threshold.reduction_matters
