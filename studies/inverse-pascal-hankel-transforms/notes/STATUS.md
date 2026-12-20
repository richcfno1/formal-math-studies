# Source and scope

P. Barry. Journal of Integer Sequences 16 (2013), Article 13.5.6. [Second Hankel conjecture, p. 18, and its conjugation on p. 17](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry3/barry252.pdf#page=18).

## Formal claim

The formulas hold over commutative rings with identity. The matrix with parameter r corresponds to the fraction at p = r+1. At r = 1 over the integers the actual index-two determinant is 3 while the unshifted prediction gives 0.

See `InvPascal.companionConjecture`, `InvPascal.shiftedConjecture`, `InvPascal.discrepancy`, `InvPascal.exampleOne`, `InvPascal.conjugateSeries` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the known LuminaBench result for p. 16 and searched for inverse Pascal-like arrays, diagonal Hankel transforms and Barry’s conjugation. No earlier resolution of the p. 18 comparison was located. The first determinant formula is credited separately.

- [LuminaBench, Inverse Pascal-like Hankel determinants, 4 December 2026](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/inverse-pascal-hankel) The first conjecture on p. 16 has a public Lean proof. This study rederives it while investigating p. 18.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
