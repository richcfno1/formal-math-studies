import Main

/-! Definitions, result types and the dependency audit of every named proof. -/

#print Preview.Net
#print Preview.Net.mix
#print Preview.Net.clip
#print Preview.Net.sol
#print Preview.Net.anchor
#print Preview.Net.balanced
#print Preview.Net.form
#print Preview.Net.energy
#print Preview.Reads
#print Preview.Uses
#print Preview.Data
#print Preview.Data.valid
#print Preview.Data.rad
#print Preview.Data.lo
#print Preview.Data.hi
#print Preview.Net.val
#print Preview.Net.midpoint
#print Preview.Net.err
#print Preview.Criterion
#print Preview.target
#print Preview.total
#print Preview.Net.possible
#print Preview.Net.rule
#print Preview.Net.policy
#print Preview.Net.unit
#print Preview.Net.green
#print Preview.Net.price
#print Preview.premium
#print Preview.Net.lowerBound
#print Preview.Net.forkK
#print Preview.Net.fork
#print Preview.Net.forkData
#print Preview.Net.incidence
#print Preview.Net.coverageNet
#print Preview.Net.coverageData
#print Preview.Net.observed
#print Preview.Net.edgeWeights

#check Preview.between
#check Preview.Net.principle
#check Preview.Net.characterization
#check Preview.Net.translate
#check Preview.Net.sharp
#check Preview.Net.least_bound
#check Preview.Net.positive_definite
#check Preview.Net.minimum
#check Preview.simulation
#check Preview.zero_path
#check Preview.Data.indistinguishable
#check Preview.Net.achieves
#check Preview.Net.minimax
#check Preview.Net.optimum
#check Preview.Net.greedy_stop
#check Preview.Net.policy_price
#check Preview.Net.synthesis
#check Preview.tight
#check Preview.Net.dual
#check Preview.Net.design
#check Preview.Net.diminishing
#check Preview.Net.val_submodular
#check Preview.Net.val_marginal
#check Preview.Net.forkGreedy
#check Preview.Net.forkMinimax
#check Preview.Net.greedyGap
#check Preview.Net.coverage_square_zero
#check Preview.Net.coverage_reduction
#check Preview.Net.induced_weight
#check Preview.Net.induced_edges
#check Preview.Net.support_prices
#check Preview.Net.optimal_tree

#print axioms Preview.between
#print axioms Preview.Net.mono
#print axioms Preview.Net.mix_zero
#print axioms Preview.Net.mix_pos
#print axioms Preview.Net.mix_sub
#print axioms Preview.Net.mix_add
#print axioms Preview.Net.mix_smul
#print axioms Preview.Net.principle
#print axioms Preview.Net.compare
#print axioms Preview.Net.available
#print axioms Preview.Net.eqn
#print axioms Preview.Net.upper
#print axioms Preview.Net.lower
#print axioms Preview.Net.above
#print axioms Preview.Net.below
#print axioms Preview.Net.subsolution
#print axioms Preview.Net.supersolution
#print axioms Preview.Net.characterization
#print axioms Preview.Net.ordered
#print axioms Preview.Net.translate
#print axioms Preview.Net.width_ok
#print axioms Preview.Net.envelope
#print axioms Preview.Net.at_zero
#print axioms Preview.Net.anchored
#print axioms Preview.Net.sharp
#print axioms Preview.Net.least_bound
#print axioms Preview.Net.symmetric
#print axioms Preview.Net.reflect
#print axioms Preview.Net.positive
#print axioms Preview.Net.twice
#print axioms Preview.Net.swap
#print axioms Preview.Net.form_symm
#print axioms Preview.Net.coercive
#print axioms Preview.Net.positive_definite
#print axioms Preview.Net.expansion
#print axioms Preview.Net.minimum
#print axioms Preview.simulation
#print axioms Preview.zero_path
#print axioms Preview.Data.rad_nonneg
#print axioms Preview.Data.inside
#print axioms Preview.Data.span
#print axioms Preview.Data.indistinguishable
#print axioms Preview.Net.fixed
#print axioms Preview.Net.achieves
#print axioms Preview.Net.pair_bound
#print axioms Preview.Net.minimax
#print axioms Preview.Net.optimum
#print axioms Preview.Net.linear_box
#print axioms Preview.Net.rule_possible
#print axioms Preview.Net.bellman
#print axioms Preview.Net.rule_le
#print axioms Preview.Net.policy_test
#print axioms Preview.Net.policy_pos
#print axioms Preview.Net.half_eq
#print axioms Preview.Net.dominated
#print axioms Preview.Net.greedy_stop
#print axioms Preview.Net.policy_sub
#print axioms Preview.Net.policy_scale
#print axioms Preview.Net.green_pos
#print axioms Preview.Net.price_pos
#print axioms Preview.Net.saving
#print axioms Preview.Net.policy_price
#print axioms Preview.Net.synthesis
#print axioms Preview.majorant
#print axioms Preview.exchange
#print axioms Preview.threshold
#print axioms Preview.tight
#print axioms Preview.cutoff_sufficient
#print axioms Preview.Net.dual
#print axioms Preview.Net.design
#print axioms Preview.Net.diminishing
#print axioms Preview.Net.radius_order
#print axioms Preview.Net.val_antitone
#print axioms Preview.Net.radius_identity
#print axioms Preview.Net.val_submodular
#print axioms Preview.Net.val_marginal
#print axioms Preview.Net.forkSum
#print axioms Preview.Net.forkEq
#print axioms Preview.Net.forkValue
#print axioms Preview.Net.forkGreedy
#print axioms Preview.Net.forkBudget
#print axioms Preview.Net.forkMinimax
#print axioms Preview.Net.greedyGap
#print axioms Preview.Net.source_mix
#print axioms Preview.Net.edge_mix
#print axioms Preview.Net.coverage_square_zero
#print axioms Preview.Net.observed_card
#print axioms Preview.Net.observed_image
#print axioms Preview.Net.source_value
#print axioms Preview.Net.collector_value
#print axioms Preview.Net.edgeWeights_nonneg
#print axioms Preview.Net.coverage_total
#print axioms Preview.Net.coverage_reduction
#print axioms Preview.Net.induced_weight
#print axioms Preview.Net.induced_edges
#print axioms Preview.Net.support_prices
#print axioms Preview.Net.optimal_tree
