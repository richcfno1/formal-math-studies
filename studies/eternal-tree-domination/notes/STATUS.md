# Source and scope

A. Clow, C. van Bommel. Ars Combinatoria 163 (2025), 29–49. [Eternal Distance-2 Domination in Trees, Conjecture 8.2 on p. 47, definition on p. 31](https://doi.org/10.61091/ars163-03).

## Formal claim

The conjecture asks about k > 2 on finite trees, using floor(k/2). The online characterization allows no knowledge of future attacks. The alternative gives a separate response schedule to each complete list.

See `Guards.counterexample`, `Guards.game_counterexample`, `Guards.literal_failure`, `Guards.online_iff`, `Guards.partition_iff`, `Guards.Uneven.unbounded` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the archived definition comparison and searched for Clow–van Bommel, tree domination and Conjecture 8.2. The online model in Cox–Meger–Messinger is distinguished from the printed list quantifiers. No prior full classification was found. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
