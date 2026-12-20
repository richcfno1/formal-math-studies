# Source and scope

P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey, J. Sawada. Theoretical Computer Science 659 (2017), 1–13. [On prefix normal words and prefix normal forms, Definition 5 and Conjecture 18, pp. 11–12 of arXiv:1611.09017](https://doi.org/10.1016/j.tcs.2016.10.015).

## Formal claim

Counts include every admissible right extension of each length without any weight restriction. This concerns reconstructing individual words and is independent of the proportion that fail a one-letter extension.

See `Prefix.conjecture18`, `Prefix.Same.unique`, `Prefix.Barrier.separate` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the author-version record and searched for Conjecture 18 and prefix normal extension counts. Lemma 17 distinguishes languages. Greedy extensions appear in Cicalese–Lipták–Rossi. No prior proof for the count sequences was located. Citation coverage was incomplete. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
