# Source and scope

P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey, J. Sawada. Theoretical Computer Science 659 (2017), 1–13. [On prefix normal words and prefix normal forms, §4.4, conjecture after Lemma 22, p. 13 of arXiv:1611.09017](https://doi.org/10.1016/j.tcs.2016.10.015).

## Formal claim

The numerator counts length-n words before extension, with append-at-right by one. Prefix normality compares every contiguous factor to the prefix with the same length.

See `PN.limit_zero`, `PN.eighth_power`, `PN.density` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the author-version comparison and web results on extension-critical prefix normal words. Balister–Gerke estimate total counts. No earlier proof of convergence for the individual lengths was identified. Citation coverage was incomplete. The catalog had no matching study. The search cannot establish priority.

- [P. Balister and S. Gerke, The asymptotic number of prefix normal words, TCS 784 (2019), 75–80](https://doi.org/10.1016/j.tcs.2019.03.036) The bias construction informs a self-contained weaker density estimate here.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
