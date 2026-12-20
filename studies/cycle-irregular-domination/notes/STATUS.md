# Source and scope

Lorenzo Mella, Anita Pasotti. Communications in Combinatorics and Optimization 11(3) (2026), 717–737. [The extended irregular domination problem, Definition 1 on p. 718 and Conjecture 10 on p. 735 (preprint Conjecture 6.1)](https://doi.org/10.22049/cco.2024.30046.2289).

## Formal claim

Centers and labels are both distinct. The required label zero covers its own center, and each other label covers vertices at precisely its indicated distance.

See `Cycles.main`, `Cycles.classification`, `Cycles.solution`, `Cycles.lower`, `Cycles.unique_cover` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source and web results for Mella–Pasotti and cycles. Wang et al. (arXiv:2611.35827) treat other congruence classes. The trureturing Mella–Pasotti result concerns paths. No prior proof for all C₄ₙ was located. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
