# Source and scope

K. Hriňáková, M. Knor, R. Škrekovski. The Art of Discrete and Applied Mathematics 1 (2018), #P1.09. [Maximum assertion in the abstract and Conjecture 1.5](https://doi.org/10.26493/2590-9770.1257.dda).

## Formal claim

The Wiener index sums over unordered pairs. The claim covers the maximum alone. The separate minimum prediction already has second-iterate counterexamples.

See `Ratio.exact_result`, `Ratio.maximum_conjecture` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the original conjecture and its restatement in the 2024 survey, Conjecture 10.8. The first iterate was known. Ghebleh and Kanso (arXiv:2401.12370) treat the minimum. A search for the authors, maximum Wiener ratio and iterated line graphs found no prior proof of the general maximum.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
