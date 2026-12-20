# Source and scope

Vladimir Gurvich, Denis Martynov, Vladislav Maximchuk, Michael Vyalyi. INTEGERS 24 (2024), G1. [On Remoteness Functions of Exact Slow k-NIM with k + 1 Piles, Conjecture 1 in §4 on p. 18](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18). [DOI 10.5281/zenodo.13909093](https://doi.org/10.5281/zenodo.13909093).

## Formal claim

The conjecture quantifies over all 0 < k < n. The witness consists of four piles of five, seven of seven and three of ten. Criticality excludes every strictly smaller vector in the coordinatewise order, including reductions by several tokens.

See `Critical.conjecture1_false`, `Critical.counterexample`, `Critical.strict_failure`, `Critical.remaining_bounds` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the scope of the journal conjecture and searched for later remoteness formulas and critical-position bounds. Results for two-pile moves and n = k + 1 cover narrower ranges. A companion study gives a different counterexample to the same conjecture, so this witness carries no separate priority claim.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
