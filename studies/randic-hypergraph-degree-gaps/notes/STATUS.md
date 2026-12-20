# Source and scope

Wei Gao. Discrete Mathematics Letters 17 (2026), 7–14. [On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs, Conjecture 5.1(2) on p. 14](https://www.dmlett.com/archive/v17/DML26_v17_pp7-14.pdf#page=8). [DOI 10.47443/dml.2025.164](https://doi.org/10.47443/dml.2025.164).

## Formal claim

For m = binomial(n,k) + r with r ≥ 1 and n ≥ 2rk, every connected maximizer satisfies 2(Δ − δ) ≥ n − 3. This refutes the degree prediction of part (2). Part (1) at complete sizes and the separate vertex-count prediction in part (2) remain undecided here.

See `Randic.printed`, `Randic.restricted`, `Randic.refute`, `Randic.family`, `Randic.existence`, `Randic.gap` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the two conclusions in part (2) separately and searched for Randić sums on uniform hypergraphs and degree-gap counterexamples. No prior disproof of this degree assertion was identified among the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
