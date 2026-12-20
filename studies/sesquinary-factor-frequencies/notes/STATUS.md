# Source and scope

F. M. Dekking. Journal of Integer Sequences 26 (2023), Article 23.2.3. [Conjectures 7–9, pp. 3–4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=3).

## Formal claim

Occurrences may overlap and use the parity of the unscaled base-3/2 digit sum. The frequencies of 00, 01, 10 and 11 are 1/10, 4/10, 4/10 and 1/10. The theorem concerns this word and its even subsequence.

See `SQ.conjecture7`, `SQ.conjecture8`, `SQ.conjecture9`, `SQ.arithmetic` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for Dekking, base 3/2, Thue–Morse and factor frequencies. Cassaigne, Espinoza, Rigo and Stipulanti (arXiv:2602.21895) establish single-symbol frequencies and language symmetries. The reviewed version reports pair frequencies experimentally. No full solution for arbitrary factors was located.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
