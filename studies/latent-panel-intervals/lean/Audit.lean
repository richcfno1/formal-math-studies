import Main

/-! Definitions, theorem signatures and axiom inventory for every named declaration. -/

#print Panel.Arcs
#print Panel.stitch
#print Panel.close
#print Panel.Clean
#print Panel.Potential
#print Panel.routes
#print Panel.costs
#print Panel.wave
#print Panel.Vertex
#print Panel.plus
#print Panel.minus
#print Panel.mirror
#print Panel.signed
#print Panel.Paired
#print Panel.Cuts
#print Panel.centered
#print Panel.Box
#print Panel.Regular
#print Panel.Inside
#print Panel.Rates
#print Panel.Rates.gap
#print Panel.Rates.avg
#print Panel.bern
#print Panel.component
#print Panel.joint
#print Panel.mark
#print Panel.moment
#print Panel.cov
#print Panel.Between
#print Panel.Matches
#print Panel.Realizes
#print Panel.raw
#print Panel.sigma
#print Panel.cap
#print Panel.loading
#print Panel.products
#print Panel.graph
#print Panel.ceiling
#print Panel.score
#print Panel.safe
#print Panel.left
#print Panel.right
#print Panel.Record
#print Panel.records
#print Panel.passes
#print Panel.low
#print Panel.high
#print Panel.lower
#print Panel.upper
#print Panel.structural
#print Panel.compatible
#print Panel.mid
#print Panel.Vote
#print Panel.Profile
#print Panel.Admissible
#print Panel.center
#print Panel.coord
#print Panel.Request
#print Panel.Satisfied
#print Panel.Accept
#print Panel.Judgment
#print Panel.Enclosed
#print Panel.ceilings
#print Panel.Calibrated
#print Panel.Informative
#print Panel.Reject
#print Panel.link
#print Panel.linkDec
#print Panel.chain

#check Panel.stitch_iff
#check Panel.route_cons
#check Panel.stays
#check Panel.direct
#check Panel.loop
#check Panel.routed
#check Panel.clean_tail
#check Panel.shorten_in
#check Panel.shorten_out
#check Panel.splice
#check Panel.cost_mem
#check Panel.cost_nonempty
#check Panel.wave_le
#check Panel.wave_root
#check Panel.wave_cap
#check Panel.wave_potential
#check Panel.auxiliary_ceiling
#check Panel.unsigned_extension
#check Panel.centered_eq
#check Panel.centered_potential
#check Panel.signed_iff
#check Panel.component_nn
#check Panel.joint_nn
#check Panel.moment_component
#check Panel.moment_eq
#check Panel.joint_mass
#check Panel.observed_mean
#check Panel.observed_cov
#check Panel.match_iff
#check Panel.sigma_pos
#check Panel.sigma_sq
#check Panel.raw_pos
#check Panel.cap_pos
#check Panel.raw_iff
#check Panel.raw_need
#check Panel.raw_lift
#check Panel.loading_pos
#check Panel.loading_eq
#check Panel.loading_iff
#check Panel.graph_paired
#check Panel.graph_iff
#check Panel.log_lift
#check Panel.criterion
#check Panel.parabola
#check Panel.cap_expand
#check Panel.frac_low
#check Panel.frac_high
#check Panel.clip_left
#check Panel.clip_right
#check Panel.nine_iff
#check Panel.path_iff
#check Panel.mem_records
#check Panel.lower_iff
#check Panel.upper_iff
#check Panel.lower_hit
#check Panel.upper_hit
#check Panel.identified
#check Panel.low_pos
#check Panel.high_lt
#check Panel.open_ends
#check Panel.closed_range
#check Panel.compatible_iff
#check Panel.vote_meet
#check Panel.vote_map
#check Panel.mid_ge
#check Panel.mid_le
#check Panel.mid_pos
#check Panel.inside_mid
#check Panel.cap_mid
#check Panel.median
#check Panel.coord_center
#check Panel.satisfaction
#check Panel.consensus
#check Panel.admissible_iff
#check Panel.judgment_iff
#check Panel.two_request
#check Panel.median_law
#check Panel.full_caps
#check Panel.calibration_iff
#check Panel.calibrated_interval
#check Panel.anchor_path
#check Panel.unanchored
#check Panel.endpoints
#check Panel.rejection_iff
#check Panel.link_swap
#check Panel.link_off
#check Panel.chain_regular
#check Panel.chain_cap
#check Panel.chain_pairs
#check Panel.chain_iff
#check Panel.chain_pin

#print axioms Panel.Arcs
#print axioms Panel.stitch
#print axioms Panel.close
#print axioms Panel.Clean
#print axioms Panel.Potential
#print axioms Panel.routes
#print axioms Panel.costs
#print axioms Panel.wave
#print axioms Panel.Vertex
#print axioms Panel.plus
#print axioms Panel.minus
#print axioms Panel.mirror
#print axioms Panel.signed
#print axioms Panel.Paired
#print axioms Panel.Cuts
#print axioms Panel.centered
#print axioms Panel.Box
#print axioms Panel.Regular
#print axioms Panel.Inside
#print axioms Panel.Rates
#print axioms Panel.Rates.gap
#print axioms Panel.Rates.avg
#print axioms Panel.bern
#print axioms Panel.component
#print axioms Panel.joint
#print axioms Panel.mark
#print axioms Panel.moment
#print axioms Panel.cov
#print axioms Panel.Between
#print axioms Panel.Matches
#print axioms Panel.Realizes
#print axioms Panel.raw
#print axioms Panel.sigma
#print axioms Panel.cap
#print axioms Panel.loading
#print axioms Panel.products
#print axioms Panel.graph
#print axioms Panel.ceiling
#print axioms Panel.score
#print axioms Panel.safe
#print axioms Panel.left
#print axioms Panel.right
#print axioms Panel.Record
#print axioms Panel.records
#print axioms Panel.passes
#print axioms Panel.low
#print axioms Panel.high
#print axioms Panel.lower
#print axioms Panel.upper
#print axioms Panel.structural
#print axioms Panel.compatible
#print axioms Panel.mid
#print axioms Panel.Vote
#print axioms Panel.Profile
#print axioms Panel.Admissible
#print axioms Panel.center
#print axioms Panel.coord
#print axioms Panel.Request
#print axioms Panel.Satisfied
#print axioms Panel.Accept
#print axioms Panel.Judgment
#print axioms Panel.Enclosed
#print axioms Panel.ceilings
#print axioms Panel.Calibrated
#print axioms Panel.Informative
#print axioms Panel.Reject
#print axioms Panel.link
#print axioms Panel.linkDec
#print axioms Panel.chain
#print axioms Panel.stitch_iff
#print axioms Panel.route_cons
#print axioms Panel.stays
#print axioms Panel.direct
#print axioms Panel.loop
#print axioms Panel.routed
#print axioms Panel.clean_tail
#print axioms Panel.shorten_in
#print axioms Panel.shorten_out
#print axioms Panel.splice
#print axioms Panel.cost_mem
#print axioms Panel.cost_nonempty
#print axioms Panel.wave_le
#print axioms Panel.wave_root
#print axioms Panel.wave_cap
#print axioms Panel.wave_potential
#print axioms Panel.auxiliary_ceiling
#print axioms Panel.unsigned_extension
#print axioms Panel.centered_eq
#print axioms Panel.centered_potential
#print axioms Panel.signed_iff
#print axioms Panel.component_nn
#print axioms Panel.joint_nn
#print axioms Panel.moment_component
#print axioms Panel.moment_eq
#print axioms Panel.joint_mass
#print axioms Panel.observed_mean
#print axioms Panel.observed_cov
#print axioms Panel.match_iff
#print axioms Panel.sigma_pos
#print axioms Panel.sigma_sq
#print axioms Panel.raw_pos
#print axioms Panel.cap_pos
#print axioms Panel.raw_iff
#print axioms Panel.raw_need
#print axioms Panel.raw_lift
#print axioms Panel.loading_pos
#print axioms Panel.loading_eq
#print axioms Panel.loading_iff
#print axioms Panel.graph_paired
#print axioms Panel.graph_iff
#print axioms Panel.log_lift
#print axioms Panel.criterion
#print axioms Panel.parabola
#print axioms Panel.cap_expand
#print axioms Panel.frac_low
#print axioms Panel.frac_high
#print axioms Panel.clip_left
#print axioms Panel.clip_right
#print axioms Panel.nine_iff
#print axioms Panel.path_iff
#print axioms Panel.mem_records
#print axioms Panel.lower_iff
#print axioms Panel.upper_iff
#print axioms Panel.lower_hit
#print axioms Panel.upper_hit
#print axioms Panel.identified
#print axioms Panel.low_pos
#print axioms Panel.high_lt
#print axioms Panel.open_ends
#print axioms Panel.closed_range
#print axioms Panel.compatible_iff
#print axioms Panel.vote_meet
#print axioms Panel.vote_map
#print axioms Panel.mid_ge
#print axioms Panel.mid_le
#print axioms Panel.mid_pos
#print axioms Panel.inside_mid
#print axioms Panel.cap_mid
#print axioms Panel.median
#print axioms Panel.coord_center
#print axioms Panel.satisfaction
#print axioms Panel.consensus
#print axioms Panel.admissible_iff
#print axioms Panel.judgment_iff
#print axioms Panel.two_request
#print axioms Panel.median_law
#print axioms Panel.full_caps
#print axioms Panel.calibration_iff
#print axioms Panel.calibrated_interval
#print axioms Panel.anchor_path
#print axioms Panel.unanchored
#print axioms Panel.endpoints
#print axioms Panel.rejection_iff
#print axioms Panel.link_swap
#print axioms Panel.link_off
#print axioms Panel.chain_regular
#print axioms Panel.chain_cap
#print axioms Panel.chain_pairs
#print axioms Panel.chain_iff
#print axioms Panel.chain_pin
