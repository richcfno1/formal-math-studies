# Source and scope

T. Thanatipanonda, E. Wong. Journal of Integer Sequences 21 (2018), Article 18.1.8. [Unnumbered lower-bound conjecture before Theorem 15, Section 4, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL21/Wong/wong7.pdf#page=15).

## Formal claim

The four inputs and the inclusive upper summation limit range independently from 0 to m−1. Repeated inputs retain distinct positions. The related equality question in Conjecture 17 is treated only in dimension four.

See `Floors.four_conjecture`, `Floors.sharp_bound`, `Floors.attained`, `Floors.thirds` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched the title, authors, Jacobsthal and Tverberg floor sums and Conjecture 17. Theorem 15 of the source gives a weaker estimate. No prior proof of the separate four-variable assertion was found in the accessible results.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
