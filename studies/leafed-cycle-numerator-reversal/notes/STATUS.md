# Source and scope

Benjamin Braun, Robert Davis, Jessica Doering, Ashley Harrison, Jenna Noll, Clifford Taylor. INTEGERS 13 (2013), A41. [Compositions Constrained by Graph Laplacian Minors, Conjecture 7.1 on p. 20](https://math.colgate.edu/~integers/n41/n41.pdf#page=20).

## Formal claim

The cycle has length 2ᵏ for k ≥ 2. The proof starts from the integer points of the Laplacian cone and proves the series identity throughout the open unit disk. Reversal appends exactly one zero, using the proved numerator degree k·2ᵏ⁻¹ − 1.

See `Leaf.conjecture`, `Leaf.refuted`, `Leaf.represents`, `Leaf.no_cancel`, `Leaf.degree_complex`, `Leaf.true_relation` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the displayed formula and searched for the leafed-cycle denominator and reversal conjecture. Earlier character methods and generating functions for these cones provide context. The search located no prior resolution of both claims and had limited coverage of related terminology.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
