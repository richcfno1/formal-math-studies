# Source and scope

J. Wang, W. Wang, W. Yang. Electronic Journal of Combinatorics 33(4) (2026), P4.18. [Conjecture 23, Section 5, p. 22](https://doi.org/10.37236/14444).

## Formal claim

The forbidden copy has five distinct vertices and uses exactly two chosen edge colors. The disproof and the two-layer maximum have existing public Lean proofs. For three or more colors the large-order conjectural bound remains outside the classification.

See `ColoredF5.sharp`, `ColoredF5.equality`, `ColoredF5.binary`, `ColoredF5.counterexample`, `ColoredF5.violates`, `ColoredF5.Valid.gap` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

A search by Wang, F5, Conjecture 23 and Trureturing found a prior public formal disproof and a sharp bound for two layers. This study adds explicit equality classifications and small-order multicolor analysis relative to the reviewed statements. No priority is claimed.

- [Trureturing, A five-vertex counterexample to the two-colored F5 bound](https://the-omega-institute.github.io/trureturing-mdbook/Problems/wang-wang-yang-2026-two-colored-f5.html) A repeated star refutes the same journal conjecture. The resource also gives the optimum for a fixed two-layer support.
- [Trureturing, The sharp two-layer bound for F5](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.html) A public Lean proof gives the maximum for two layers at every n ≥ 6.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
