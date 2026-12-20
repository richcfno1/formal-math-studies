# Source and scope

Z. Füredi, A. Imolay, Á. Schweitzer. Electronic Journal of Combinatorics 33(2) (2026), P2.47. [Unnumbered zero-error conjecture following Lemma 7, equation (2.1), Section 2.2, p. 5](https://doi.org/10.37236/14969).

## Formal claim

Each class contains at least two disjoint blocks and every two blocks from different classes intersect. The conjectured universal zero-error bound fails at k = 3. The optimal bound for k ≥ 4 is outside the classification.

See `Cross.sharp`, `Cross.counterexample`, `Cross.exception`, `Cross.minimum_slack`, `Cross.runner_up` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source and preprint record arXiv:2510.01509 and searched for cross-intersecting matchings, the authors and affine-plane counterexamples. The plane is classical. No earlier application refuting this zero-error claim or proving the classification was found.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
