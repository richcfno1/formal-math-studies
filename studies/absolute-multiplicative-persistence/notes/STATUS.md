# Source and scope

T. Lamont-Smith. Journal of Integer Sequences 24 (2021), Article 21.6.7. [Conjectures 7 and 8, p. 22, and the related Conjecture 2, p. 5](https://cs.uwaterloo.ca/journals/JIS/VOL24/Lamont/lamont5.pdf#page=22).

## Formal claim

Each digit-product trajectory uses one fixed base. Bijective digits are 1 through b and allow unary notation, whereas ordinary digits run from 0 to b−1 with b ≥ 2. The minimum formula concerns positive levels and gives 110 at level ten, correcting the entry in Table 39.

See `Lamont.conjecture7`, `Lamont.unique_base`, `Lamont.conjecture8`, `Lamont.conjecture2`, `Lamont.simultaneous`, `Lamont.three_points` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for Lamont-Smith, bijective numeration, absolute persistence and Conjecture 7 and reviewed the earlier OEIS A330152 comparison. Most results concern ordinary digits or fixed bases. Few direct matches surfaced and the accessible material contained no earlier proof of the principal minimum formula.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
