# Source and scope

Antonio M. Oller-Marcén, José María Grau. Journal of Integer Sequences 14 (2011), Article 11.6.8. [On the Base-b Expansion of the Number of Trailing Zeros of bᵏ!, Conjectures 23 and 26 on p. 15 and digit convention on p. 4](https://cs.uwaterloo.ca/journals/JIS/VOL14/Oller/oller3.pdf#page=15).

## Formal claim

A terminating expansion is represented by its infinite tail of maximal digits. Zero difference has length zero by convention. At the common witness the difference is positive and equals 2569, with exactly two disagreeing digits.

See `Trail.journal23`, `Trail.refutation`, `Trail.sharp`, `Trail.counter` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

The recorded Lean proofs of both statements predate this study. Web results on factorial digit agreement also identify a public audit of LuminaBench’s Conjecture 23 proof. This is a secondary formal proof. The catalog had no matching study. The search cannot establish priority.

- [LuminaBench, Digit agreement for factorial trailing zeros (4 December 2026)](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/factorial-digit-agreement) Lean proof of Conjecture 23.
- [wray-lee, oeis-conjectures-lean, JIS_11_6_8.lean at a5c7084](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/JIS_11_6_8.lean) Prior refutation of Conjecture 26 with the same base and exponent.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
