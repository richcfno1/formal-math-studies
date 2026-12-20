# Source and scope

R. Erveš, J. Žerovnik. Symmetry 13 (2021), 809. [On 2-Rainbow Domination Number of Generalized Petersen Graphs P(5k,k), sharpness conjecture in §3 on p. 10 for Theorem 1](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-00809/article_deploy/symmetry-13-00809.pdf#page=10). [DOI 10.3390/sym13050809](https://doi.org/10.3390/sym13050809).

## Formal claim

For k congruent to 0 or 4 modulo 10 the proposed upper bound is one unit too large. A weight-18 labeling of P(20,4) gives a concrete witness. The odd steps and the separate claims about P(5k,2k) are outside this classification.

See `Rainbow.counterexample`, `Rainbow.classification`, `Rainbow.exactValue`, `Rainbow.infinite` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the sharpness statement and searched for exact values on P(5k,k), including P(20,4). Theorem 2 of Mathematics 11 (2023), 2271 restates bounds. The searches found no earlier even-step classification and may miss unindexed work.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
