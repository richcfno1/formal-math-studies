# Source and scope

J. Cera da Conceição. Journal of Integer Sequences 26 (2023), Article 23.9.7. [Conjecture 28, p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25).

## Formal claim

The journal statement uses coprime nonzero integer parameters, nonzero terms at positive indices and nonzero discriminant. Density is taken on 1 ≤ n ≤ N. Infinitely many exceptions remain compatible with this result.

See `Cera.conjecture28`, `Cera.simultaneous`, `Cera.power_saving` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the journal conjecture and its arXiv:2410.04857 version in the study record. Searches for Lucas multinomial Catalan numbers, density, integrality and Conjecture 28 found no prior full proof. The source’s cofiniteness result addresses a stronger property under different hypotheses.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
