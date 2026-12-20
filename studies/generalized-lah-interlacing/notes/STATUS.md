# Source and scope

Aleks Žigon Tankosič. Journal of Integer Sequences 26 (2023), Article 23.2.6. [The (l, r)-Lah Numbers, Conjecture 10 on p. 14, equations (21) and (28) on pp. 8 and 13](https://cs.uwaterloo.ca/journals/JIS/VOL26/Tankosic/tank2.pdf#page=14).

## Formal claim

The row index satisfies n ≥ r ≥ 1. Coefficients count tuples of partitions into lists with shared block minima. Strict interlacing concerns roots remaining after the common factor X^r is removed.

See `Lah.conjecture10`, `Lah.multiplicities`, `Lah.strict_interlacing`, `Lah.interlacing`, `Lah.formula28`, `Lah.recurrence` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the journal conjecture and Shankar's Table 1 with the accompanying (r,r) initialization. The existing stability theorem covers real-rootedness. This study supplies a direct root comparison for varying shifts. No priority claim is made.

- [Umesh Shankar, Multivariate stability of powered triangular recurrences and parametrised Eulerian polynomials, Theorem B and Table 1 (2026)](https://arxiv.org/abs/2609.15651) The Lah specialization with the (r,r) start implies Conjecture 10.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
