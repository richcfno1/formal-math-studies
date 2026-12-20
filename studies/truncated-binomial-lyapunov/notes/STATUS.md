# Source and scope

Alexandre Gueganic, Granger Carty, Yujin H. Kim, Steven J. Miller, Alina Shubina, Shannon Sweitzer, Eric Winsor, Jianing Yang. The Fibonacci Quarterly 57 (2019), 109–125. [Limiting Distributions in Generalized Zeckendorf Decompositions, Conjecture 3.3 on p. 118](https://www.fq.math.ca/Papers/57-2/miller02162019.pdf#page=10).

## Formal claim

Bin n has size n and each allowed subset is equally likely. Distinct choices retain their multiplicity even when their represented integers coincide. The formal proof establishes the Lyapunov condition with δ = 2 and leaves the probabilistic central limit theorem as an external implication.

See `Bins.journal`, `Bins.natural`, `Bins.real_cutoff`, `Bins.rate`, `Bins.probability` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Compared Conjecture 3.3 to the bin sizes and weighting in the journal article. Searches by title, generalized Zeckendorf decompositions and Lyapunov conditions for truncated binomials found no earlier full result among the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
