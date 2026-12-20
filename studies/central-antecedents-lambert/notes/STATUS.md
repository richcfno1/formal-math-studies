# Source and scope

Paul Barry. Journal of Integer Sequences 23 (2020), Article 20.8.3. [On the Central Antecedents of Integer (and Other) Sequences, Conjecture 14 on p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL23/Barry/barry444.pdf#page=12).

## Formal claim

All coefficient identities are formal over the rationals. The printed ratio has a zero denominator at (m,n)=(0,1), where direct extraction gives −1. The classification also covers series of constant term zero.

See `Barry.conjecture14`, `Barry.shifted_transfer`, `Barry.printed_formula`, `Barry.unit_classification`, `Barry.nonunit_classification`, `Barry.barry_classification` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the journal reference and indexed ProbXiv record of a prior Lagrange-inversion solution. The record frames the standard case m ≥ 2. This study also handles small parameters and classifies all preimages. No priority claim is made.

- [ProbXiv, solution record for On the Central Antecedents of Integer (and Other) Sequences, 17 August 2026](https://probxiv.com/problems/on-the-central-antecedents-of-integer-and-other-sequences) Prior Lagrange–Bürmann proof of the Lambert W identity.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
