# Source and scope

Clark Kimberling, P. J. C. Moses. Journal of Integer Sequences 24 (2021), Article 21.3.3. [Complementary Equations with Advanced Subscripts, §4, Conjecture 8 and equation (10), p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL24/Kimberling/kimb23.pdf#page=9).

## Formal claim

The printed gap formula uses the values of a, while the surrounding discussion concerns the indices r where aₙ=7n+4. The formal proof distinguishes these sequences and also controls discrepancy in progressions with step prime to three.

See `Complementary.conjecture8_indices`, `Complementary.printed_gaps`, `Complementary.printed_false`, `Complementary.affine_rigidity`, `Complementary.all_bases`, `Complementary.arithmetic` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Compared the journal statement and the study’s prior-art record. That record identifies Section 8.1 of Gupta's preprint as resolving both readings. The Zenodo PDF was inaccessible during this follow-up. No priority claim is made.

- [Naitik Gupta, Gap Frequencies in a Complementary Sequence of Kimberling and Moses, §8.1 (13 December 2026)](https://zenodo.org/records/25172515/files/Gap-Frequencies.pdf) Previous resolution of the gap and recurrence question, including the two readings.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
