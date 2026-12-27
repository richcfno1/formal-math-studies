import Main

/-! Print definitions, statements and the dependencies of every declaration. -/

#print Traffic.Cyclic
#print Traffic.drift
#print Traffic.Loop
#print Traffic.FloorSpeed
#print Traffic.work
#print Traffic.gap
#print Traffic.cost
#print Traffic.block
#print Traffic.peak
#print Traffic.age
#print Traffic.back
#print Traffic.clock
#print Traffic.wave
#print Traffic.phase
#print Traffic.Reflection
#print Traffic.Anchored
#print Traffic.Transfer
#print Traffic.marker
#print Traffic.profile
#print Traffic.oneSlow
#print Traffic.Touch
#print Traffic.visits
#print Traffic.contact
#print Traffic.Tests
#print Traffic.Separated
#print Traffic.terminal
#print Traffic.spike
#print Traffic.bottleneck
#print Traffic.base
#print Traffic.MaskRules
#print Traffic.charge
#print Traffic.oneFast
#print Traffic.Identifies

#check Traffic.floor_periodic
#check Traffic.drift_add
#check Traffic.drift_step
#check Traffic.loop_iff
#check Traffic.gap_zero
#check Traffic.movement
#check Traffic.parallel
#check Traffic.gap_nonneg
#check Traffic.gap_cyclic
#check Traffic.work_le_drift
#check Traffic.moved
#check Traffic.work_le
#check Traffic.work_attains
#check Traffic.work_eq_iff
#check Traffic.block_add
#check Traffic.block_step
#check Traffic.peak_hit
#check Traffic.age_spec
#check Traffic.age_min
#check Traffic.short_le_peak
#check Traffic.peak_nonneg
#check Traffic.age_zero
#check Traffic.block_le
#check Traffic.peak_reset
#check Traffic.peak_step
#check Traffic.peak_cyclic
#check Traffic.back_min
#check Traffic.back_spec
#check Traffic.clock_bound
#check Traffic.tail_split
#check Traffic.drift_floor
#check Traffic.wave_le
#check Traffic.must_wait
#check Traffic.can_wait
#check Traffic.arrival
#check Traffic.phase_eq
#check Traffic.phase_cyclic
#check Traffic.peak_anchored
#check Traffic.reflection_nonneg
#check Traffic.reflection_lower
#check Traffic.reflection_trace
#check Traffic.automatic_anchor
#check Traffic.reflect_hit
#check Traffic.age_nearest
#check Traffic.reflection_unique
#check Traffic.transfer_reflect
#check Traffic.phase_transfer
#check Traffic.basin_iff
#check Traffic.strict_basin
#check Traffic.wave_gap
#check Traffic.error_flat
#check Traffic.phase_iff
#check Traffic.rotates
#check Traffic.rotation_iff
#check Traffic.rotating_by
#check Traffic.rotation_basin
#check Traffic.wrap_mod
#check Traffic.slow_cyclic
#check Traffic.slow_floor
#check Traffic.slow_back
#check Traffic.profile_cyclic
#check Traffic.profile_valid
#check Traffic.profile_drift
#check Traffic.profile_loop
#check Traffic.profile_transfer
#check Traffic.marker_anchor
#check Traffic.profile_age
#check Traffic.sharp_rotation
#check Traffic.long_touch
#check Traffic.contact_exists
#check Traffic.contact_hit
#check Traffic.short_contact
#check Traffic.contact_le
#check Traffic.contact_extra
#check Traffic.work_under
#check Traffic.contact_iff
#check Traffic.contact_by
#check Traffic.finite_separation
#check Traffic.positive_separation
#check Traffic.contact_eventually
#check Traffic.terminal_flow
#check Traffic.stays
#check Traffic.fixed_iff
#check Traffic.terminal_iff
#check Traffic.early_stationary_iff
#check Traffic.late_stationary_iff
#check Traffic.fixed_by
#check Traffic.spike_cyclic
#check Traffic.spike_nonneg
#check Traffic.bottle_cyclic
#check Traffic.bottle_floor
#check Traffic.bottle_sep
#check Traffic.before_spike
#check Traffic.at_spike
#check Traffic.spike_loop
#check Traffic.spike_cost
#check Traffic.spike_delay
#check Traffic.sharp_delay
#check Traffic.constant_floor
#check Traffic.base_le
#check Traffic.slow_contact
#check Traffic.fast_terminal
#check Traffic.equal_offsets
#check Traffic.equal_le
#check Traffic.terminal_identifies_contact
#check Traffic.contact_rules
#check Traffic.rules_unique
#check Traffic.charge_parts
#check Traffic.charge_nonneg
#check Traffic.mask_iff
#check Traffic.base_nonpos
#check Traffic.base_step
#check Traffic.zero_signal
#check Traffic.base_flat
#check Traffic.fast_period
#check Traffic.fast_floor
#check Traffic.identifies_iff

#print axioms Traffic.Cyclic
#print axioms Traffic.drift
#print axioms Traffic.Loop
#print axioms Traffic.FloorSpeed
#print axioms Traffic.floor_periodic
#print axioms Traffic.drift_add
#print axioms Traffic.drift_step
#print axioms Traffic.loop_iff
#print axioms Traffic.work
#print axioms Traffic.gap
#print axioms Traffic.gap_zero
#print axioms Traffic.movement
#print axioms Traffic.parallel
#print axioms Traffic.gap_nonneg
#print axioms Traffic.gap_cyclic
#print axioms Traffic.cost
#print axioms Traffic.work_le_drift
#print axioms Traffic.moved
#print axioms Traffic.work_le
#print axioms Traffic.work_attains
#print axioms Traffic.work_eq_iff
#print axioms Traffic.block
#print axioms Traffic.block_add
#print axioms Traffic.block_step
#print axioms Traffic.peak
#print axioms Traffic.peak_hit
#print axioms Traffic.age
#print axioms Traffic.age_spec
#print axioms Traffic.age_min
#print axioms Traffic.short_le_peak
#print axioms Traffic.peak_nonneg
#print axioms Traffic.age_zero
#print axioms Traffic.block_le
#print axioms Traffic.peak_reset
#print axioms Traffic.peak_step
#print axioms Traffic.peak_cyclic
#print axioms Traffic.back
#print axioms Traffic.back_min
#print axioms Traffic.back_spec
#print axioms Traffic.clock
#print axioms Traffic.clock_bound
#print axioms Traffic.wave
#print axioms Traffic.tail_split
#print axioms Traffic.drift_floor
#print axioms Traffic.wave_le
#print axioms Traffic.must_wait
#print axioms Traffic.can_wait
#print axioms Traffic.arrival
#print axioms Traffic.phase
#print axioms Traffic.phase_eq
#print axioms Traffic.phase_cyclic
#print axioms Traffic.Reflection
#print axioms Traffic.Anchored
#print axioms Traffic.peak_anchored
#print axioms Traffic.reflection_nonneg
#print axioms Traffic.reflection_lower
#print axioms Traffic.reflection_trace
#print axioms Traffic.automatic_anchor
#print axioms Traffic.reflect_hit
#print axioms Traffic.age_nearest
#print axioms Traffic.reflection_unique
#print axioms Traffic.Transfer
#print axioms Traffic.transfer_reflect
#print axioms Traffic.phase_transfer
#print axioms Traffic.basin_iff
#print axioms Traffic.strict_basin
#print axioms Traffic.wave_gap
#print axioms Traffic.error_flat
#print axioms Traffic.phase_iff
#print axioms Traffic.rotates
#print axioms Traffic.rotation_iff
#print axioms Traffic.rotating_by
#print axioms Traffic.rotation_basin
#print axioms Traffic.marker
#print axioms Traffic.profile
#print axioms Traffic.oneSlow
#print axioms Traffic.wrap_mod
#print axioms Traffic.slow_cyclic
#print axioms Traffic.slow_floor
#print axioms Traffic.slow_back
#print axioms Traffic.profile_cyclic
#print axioms Traffic.profile_valid
#print axioms Traffic.profile_drift
#print axioms Traffic.profile_loop
#print axioms Traffic.profile_transfer
#print axioms Traffic.marker_anchor
#print axioms Traffic.profile_age
#print axioms Traffic.sharp_rotation
#print axioms Traffic.Touch
#print axioms Traffic.visits
#print axioms Traffic.contact
#print axioms Traffic.long_touch
#print axioms Traffic.contact_exists
#print axioms Traffic.contact_hit
#print axioms Traffic.short_contact
#print axioms Traffic.contact_le
#print axioms Traffic.contact_extra
#print axioms Traffic.work_under
#print axioms Traffic.Tests
#print axioms Traffic.contact_iff
#print axioms Traffic.Separated
#print axioms Traffic.contact_by
#print axioms Traffic.finite_separation
#print axioms Traffic.positive_separation
#print axioms Traffic.contact_eventually
#print axioms Traffic.terminal
#print axioms Traffic.terminal_flow
#print axioms Traffic.stays
#print axioms Traffic.fixed_iff
#print axioms Traffic.terminal_iff
#print axioms Traffic.early_stationary_iff
#print axioms Traffic.late_stationary_iff
#print axioms Traffic.fixed_by
#print axioms Traffic.spike
#print axioms Traffic.bottleneck
#print axioms Traffic.spike_cyclic
#print axioms Traffic.spike_nonneg
#print axioms Traffic.bottle_cyclic
#print axioms Traffic.bottle_floor
#print axioms Traffic.bottle_sep
#print axioms Traffic.before_spike
#print axioms Traffic.at_spike
#print axioms Traffic.spike_loop
#print axioms Traffic.spike_cost
#print axioms Traffic.spike_delay
#print axioms Traffic.sharp_delay
#print axioms Traffic.constant_floor
#print axioms Traffic.base
#print axioms Traffic.base_le
#print axioms Traffic.slow_contact
#print axioms Traffic.fast_terminal
#print axioms Traffic.equal_offsets
#print axioms Traffic.equal_le
#print axioms Traffic.terminal_identifies_contact
#print axioms Traffic.MaskRules
#print axioms Traffic.contact_rules
#print axioms Traffic.rules_unique
#print axioms Traffic.charge
#print axioms Traffic.charge_parts
#print axioms Traffic.charge_nonneg
#print axioms Traffic.mask_iff
#print axioms Traffic.base_nonpos
#print axioms Traffic.base_step
#print axioms Traffic.zero_signal
#print axioms Traffic.base_flat
#print axioms Traffic.oneFast
#print axioms Traffic.fast_period
#print axioms Traffic.fast_floor
#print axioms Traffic.Identifies
#print axioms Traffic.identifies_iff
