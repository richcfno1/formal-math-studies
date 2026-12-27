import Main

-- Mass
#print Marriage.Strict
#print axioms Marriage.Strict
#print Marriage.Stable
#print axioms Marriage.Stable
#print Marriage.pre
#print axioms Marriage.pre
#print Marriage.col
#print axioms Marriage.col
#print Marriage.slack
#print axioms Marriage.slack
#print Marriage.Fair
#print axioms Marriage.Fair
#print axioms Marriage.moment
#check Marriage.tight
#print axioms Marriage.tight

-- Quantile
#print Marriage.Hits
#print axioms Marriage.Hits
#print axioms Marriage.endpoint
#print axioms Marriage.endpoints
#print axioms Marriage.earlier
#print axioms Marriage.hit_exists
#print axioms Marriage.hit_unique
#print Marriage.Slice
#print axioms Marriage.Slice
#print axioms Marriage.other_end
#check Marriage.rounding
#print axioms Marriage.rounding
#check Marriage.slice_stable
#print axioms Marriage.slice_stable

-- Changes
#print Marriage.Moves
#print axioms Marriage.Moves
#print Marriage.Mutual
#print axioms Marriage.Mutual
#print Marriage.Forest
#print axioms Marriage.Forest
#print Marriage.Thin
#print axioms Marriage.Thin
#print axioms Marriage.forest_mono
#print axioms Marriage.unchanged
#check Marriage.change_at
#print axioms Marriage.change_at
#check Marriage.synchronize
#print axioms Marriage.synchronize
#print Marriage.Linked
#print axioms Marriage.Linked
#print Marriage.Reports
#print axioms Marriage.Reports
#print Marriage.Common
#print axioms Marriage.Common
#print Marriage.Feasible
#print axioms Marriage.Feasible
#check Marriage.simultaneous
#print axioms Marriage.simultaneous

-- Samples
#print Marriage.trace
#print axioms Marriage.trace
#print Marriage.Samples
#print axioms Marriage.Samples
#print axioms Marriage.sample
#print axioms Marriage.unit_sample

-- Decompose
#print Marriage.cuts
#print axioms Marriage.cuts
#print axioms Marriage.cuts_bound
#print Marriage.Resolution
#print axioms Marriage.Resolution
#print axioms Marriage.resolve
#check Marriage.decompose
#print axioms Marriage.decompose
#check Marriage.integer_decompose
#print axioms Marriage.integer_decompose

-- Atoms
#print Marriage.atom
#print axioms Marriage.atom
#print Marriage.pair
#print axioms Marriage.pair
#print axioms Marriage.atom_pre
#print axioms Marriage.atom_flip
#print axioms Marriage.atom_fair
#print axioms Marriage.pre_add
#print axioms Marriage.combine
#print axioms Marriage.mixture

-- Orders
#print Marriage.Coherent
#print axioms Marriage.Coherent
#print Marriage.Aligned
#print axioms Marriage.Aligned
#print axioms Marriage.slice_at
#print axioms Marriage.infer_order
#check Marriage.exact_alignment
#print axioms Marriage.exact_alignment
#check Marriage.support_order
#print axioms Marriage.support_order

-- Bridge
#print Marriage.label
#print axioms Marriage.label
#print axioms Marriage.label_inj
#print Marriage.score
#print axioms Marriage.score
#print axioms Marriage.score_strict
#print axioms Marriage.fixed_outside
#print axioms Marriage.score_top
#print axioms Marriage.bridge_wins
#print Marriage.left
#print axioms Marriage.left
#print axioms Marriage.strict_left
#print axioms Marriage.poles
#print Marriage.twist
#print axioms Marriage.twist
#print axioms Marriage.twist_out
#print axioms Marriage.fixed_col
#print axioms Marriage.atom_exchange

-- Mask
#print Marriage.worker
#print axioms Marriage.worker
#print Marriage.firm
#print axioms Marriage.firm
#print axioms Marriage.no_move_agree
#print axioms Marriage.no_move_col
#check Marriage.mask_bound
#print axioms Marriage.mask_bound

-- Obstruction
#print axioms Marriage.lock_row
#print axioms Marriage.lock_col
#print axioms Marriage.in_support
#check Marriage.obstruction
#print axioms Marriage.obstruction

-- Frontier
#print Marriage.Fits
#print axioms Marriage.Fits
#print Marriage.Spares
#print axioms Marriage.Spares
#print Marriage.UnsafePoint
#print axioms Marriage.UnsafePoint
#print Marriage.select
#print axioms Marriage.select
#print axioms Marriage.two
#check Marriage.sharp
#print axioms Marriage.sharp
#print Marriage.Expansion
#print axioms Marriage.Expansion
#print axioms Marriage.supported
#check Marriage.mask_iff
#print axioms Marriage.mask_iff

-- Synchrony
#print Marriage.binary
#print axioms Marriage.binary
#print axioms Marriage.binary_only
#print axioms Marriage.binary_poles
#check Marriage.synchrony_iff
#print axioms Marriage.synchrony_iff
#print axioms Marriage.trim_row
#print axioms Marriage.flip_forest

-- Circular
#print Marriage.forward
#print axioms Marriage.forward
#print Marriage.reverse
#print axioms Marriage.reverse
#print axioms Marriage.circular_strict
#print Marriage.colors
#print axioms Marriage.colors
#print Marriage.across
#print axioms Marriage.across
#print Marriage.down
#print axioms Marriage.down
#print axioms Marriage.across_sum
#print axioms Marriage.down_sum
#print Marriage.band
#print axioms Marriage.band
#print Marriage.rline
#print axioms Marriage.rline
#print Marriage.cline
#print axioms Marriage.cline
#print axioms Marriage.readings

-- Band
#print axioms Marriage.colors_fair
#print axioms Marriage.band_next
#print axioms Marriage.band_add
#print axioms Marriage.all_bands
#print axioms Marriage.next_band

-- Simplex
#print axioms Marriage.periodic_one
#print axioms Marriage.flat_bands
#check Marriage.simplex
#print axioms Marriage.simplex
#print Marriage.drift
#print axioms Marriage.drift
#check Marriage.common_simplex
#print axioms Marriage.common_simplex

-- Denominator
#print Marriage.Shared
#print axioms Marriage.Shared
#check Marriage.common_atom
#print axioms Marriage.common_atom
#check Marriage.force_uniform
#print axioms Marriage.force_uniform
#print Marriage.adjacent
#print axioms Marriage.adjacent
#check Marriage.adjacent_step
#print axioms Marriage.adjacent_step
#check Marriage.denominator
#print axioms Marriage.denominator

-- Main
