# Source and scope

A. Petojević, J. L. Palacios, S. Orlić. Mathematics 14 (2026), Article 2174. [Unnumbered monotonicity conjecture at the end of Section 3, p. 13](https://doi.org/10.3390/math14122174).

## Formal claim

For n ≥ 4 each step has 2 ≤ d < n−1, where d counts path vertices. The index sums the larger of the two directional mean first hitting times for every unordered pair.

See `Broom.literal`, `Broom.increment`, `Broom.gain` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched broom hitting-time monotonicity and reviewed partial handle ranges in the source and later edge-relocation work. The abstract of arXiv:2611.34295 addresses extrema over all graphs. No solution covering every broom step was identified in the results reviewed.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
