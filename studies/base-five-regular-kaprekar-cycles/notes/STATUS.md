# Source and scope

Anthony Kay, Katrina Downes-Ward. Journal of Integer Sequences 25 (2022), 22.6.7. [Fixed Points and Cycles of the Kaprekar Transformation: 1. Odd Bases, conjecture before Theorem 15 on p. 20 with (19)–(20) on p. 18](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kay/kay5.pdf#page=20).

## Formal claim

Regularity requires positive counts for every digit and more fours than zeros, with exactly one zero in the primitive case. The formal treatment connects integer dynamics to digit counts at fixed width. It counts cyclic members separately from their periods.

See `Kaprekar.conjecture`, `Kaprekar.converse`, `Kaprekar.primitive_iff`, `Kaprekar.all_regular`, `Kaprekar.sharp_length`, `Kaprekar.count_members` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked Kay and Downes-Ward against Guo's public manuscript of 15 December 2026. Corollary 8 on p. 5 explicitly settles this conjecture. Theorem 2 and the later counting and period results also overlap the formalization. The earlier search had missed this manuscript.

- [Junren Guo, Tripartite Partitions and Periods of Regular Kaprekar Cycles in Base 5, Figshare v2, 15 December 2026](https://doi.org/10.6084/m9.figshare.35328643.v2) Theorem 2 gives the partition classification. Corollary 8 on p. 5 explicitly resolves the Kay–Downes-Ward conjecture. The manuscript also addresses periods and enumeration.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
