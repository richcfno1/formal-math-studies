# Source and scope

T. Mullen, R. Nowakowski. INTEGERS 20 (2020), G8. [The Self-Referential Impartial Game Minnie, Conjecture 1 on p. 10 and rules on p. 2](https://math.colgate.edu/~integers/ug8/ug8.pdf#page=10).

## Formal claim

A move removes at most the current minimum positive size from one chosen heap and drops any emptied heap. The unique reduction statement fixes a particular smallest heap, with repeated sizes allowed.

See `Minnie.conjecture1`, `Minnie.unique_reduction`, `Minnie.all_heaps` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the thesis and journal comparison and searched for Mullen–Nowakowski, losing positions and Minnie. The thesis states the same conjecture. ALBUS has different move rules. No earlier solution was identified. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
