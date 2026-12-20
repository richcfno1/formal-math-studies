# Source and scope

Guilherme Zeus Dantas e Moura, Andrew Keisling, Astrid Lilly, Annika Mauro, Steven J. Miller, Matthew Phang, Santiago Velazquez Iannuzzelli. The Fibonacci Quarterly 61 (2023), 257–274. [Recurrence Relations for S-Legal Index Difference Sequences, Conjecture 2.9 on p. 265](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9).

## Formal claim

With forbidden differences [1,k] minus {k − 2}, the recurrence is a(n+1) = a(n) + a(n−k). It cannot start at n = k + 1. The first failure at k = 7 and n = 22 corrects a numerical remark outside the conjectured range.

See `Lid.journal`, `Lid.sharp_start`, `Lid.sharp_parameter`, `Lid.sharp_bound`, `Lid.maximum_unique` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

The sufficient conditions of Theorem 3.10 leave out k = 8. Searches by S-LID, forbidden distances and conjecture number found no earlier proof at every parameter. Conjecture 2.8 allows a different short distance.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
