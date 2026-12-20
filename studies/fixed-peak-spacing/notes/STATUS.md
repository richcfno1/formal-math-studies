# Source and scope

S. Billey, K. Burdzy, B. E. Sagan. Journal of Integer Sequences 16 (2013), Article 13.6.1. [Permutations with given peak set, Conjecture 19(a), p. 14, with a note on p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL16/Billey/billey2.pdf#page=14).

## Formal claim

Gaps include the two distances to 0 and n+1. For infeasible peak counts all candidate sets tie at zero, with a literal failure at (5,3) and vacuity for s > n. Part (b) is excluded.

See `Peak.conjecture19a`, `Peak.allParameters`, `Peak.literalException`, `Peak.peakTransfer`, `Peak.improvement` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source note and searched for fixed peak counts, Billey–Burdzy–Sagan and equidistribution. Kasraoui allows the peak count to vary and uses a different last part. The public counterexample for part (b) concerns ordering. No earlier general fixed-count proof was identified. The catalog had no matching study. The search cannot establish priority.

- [A. Kasraoui, The most frequent peak set of a random permutation, Theorem 1.1](https://arxiv.org/abs/1210.5869) Related unrestricted maximization credited by the source's note.
- [mikesellitto, A counterexample to part (b) of the Equidistribution Conjecture for peak sets (2026)](https://isitsolved.com/journal/2611.00473/a-counterexample-to-part-b-of-the-equidistribution) Resolves a separate part of the conjecture.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
