# Source and scope

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.17 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

## Formal claim

The published claim supposes the two distances differ by a number indivisible by three. The opening rule covers all positive distances after division by their gcd. Play starts at a marked zero and forbids only repeated destinations.

See `ThirdTurn.conjecture417`, `ThirdTurn.classification`, `ThirdTurn.openings`, `ThirdTurn.distinct` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the step-difference condition and searched for Conjecture 4.17 and the three-row board family. Liang's fixed-rule periodicity result does not give these opening values. Some full texts and citation lists were unavailable and no earlier full answer was located.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
