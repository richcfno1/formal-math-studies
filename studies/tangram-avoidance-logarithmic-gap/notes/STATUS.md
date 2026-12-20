# Source and scope

M. Dębski, J. Grytczuk, B. Pawlik, J. Przybyło, M. Śleszyńska-Nowak. Annals of Combinatorics 29 (2025), 905–920. [Problem 1, Section 5](https://doi.org/10.1007/s00026-024-00736-9).

## Formal claim

Each cut leaves nonempty consecutive pieces whose permutation can form two equal words. The negative answer to Problem 1 and the interleaving lemma are formalized. The additional upper bound and second-order asymptotic in the exposition rely on two external existence lemmas and are outside the Lean claim.

See `Tangrams.problem1_false`, `Tangrams.divergence`, `Tangrams.three_logs`, `Tangrams.interleave` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the journal question and arXiv:2407.03819 and searched the title, cut number, logarithmic gap and Problem 1. Ochem and Pierron settle the fixed k = 4 case. No previous solution of the additive-constant problem was located. Some problem databases were available only through indexed excerpts.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
