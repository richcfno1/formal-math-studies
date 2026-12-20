# Source and scope

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.11 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

## Formal claim

Both distances are positive and their sum equals half the board size. After division by the gcd, an even sum allows either opening. For sums congruent to 1 or 3 modulo four the winning reduced step is respectively odd or even.

See `HalfTurn.conjecture411`, `HalfTurn.openings`, `HalfTurn.generalized`, `HalfTurn.normalized` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the statement against Remark 4.12, which covers two odd steps. Searches by conjecture number, Arun's partial results and Liang's periodicity theorem revealed no full opening classification. Access to some journal full texts and citation records was limited.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
