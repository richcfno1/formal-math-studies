# Source and scope

V. Sivaraman, D. Slilaty. Journal of Combinatorial Mathematics and Combinatorial Computing 130 (2026), 19–32. [Unnumbered conjecture following Proposition 5.3, p. 28](https://doi.org/10.61091/jcmcc130-02).

## Formal claim

A forbidden subgraph is minimal with respect to induced subgraphs. Representation uses a bijection to the arcs of an orientation of a finite simple graph. The disproof targets minimality and is consistent with the nonrepresentability conclusion of Proposition 5.3.

See `Squares.counterexample`, `Squares.restricted_false`, `Squares.classification`, `Squares.Example.unique`, `Squares.Example.minimal` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for Sivaraman and Slilaty, the title, strings of quadrilaterals and the conjecture after Proposition 5.3. The straight case in Proposition 5.4 leaves the bent case open. The direct indexed hits were sparse and showed no earlier counterexample.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
