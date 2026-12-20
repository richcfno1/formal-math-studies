# Source and scope

Pinhe Chen. Mathematics 14(11) (2026), 1797. [Refined Nordhaus–Gaddum-Type Bounds for Roman and Total Domination on δ-Complement Graphs, §6.2, Conjecture 4](https://doi.org/10.3390/math14111797).

## Formal claim

Total domination requires selected vertices to have selected neighbors. In the degree-class application the δ-complement keeps all cross edges. Equality requires no cross edges and one perfect matching on each part in one of the graphs.

See `DeltaTotal.chen`, `DeltaTotal.equality`, `DeltaTotal.Partners.bound`, `DeltaTotal.Partners.no_shared`, `DeltaTotal.Partners.equality` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source and prior Lean proof record. A web check for Chen and the delta complement also found the Nistal attribution in MathWorld. This study gives a partition argument and equality analysis. No priority claim is made.

- [Jaime Nistal, Chen’s total-domination conjecture for the delta complement, Palomar Registry (27 November 2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000025&version=1) Prior resolution of Chen’s inequality.
- [Jaime Nistal, formal proof in conjecture-lab, commit 519eaf69](https://github.com/n1stal/conjecture-lab/blob/519eaf69d1aa38f53663759817c66aee8f105698/results/delta-complement-total-domination/Palomar/ChenTotalDomination/Solution.lean)

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
