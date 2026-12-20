# Source and scope

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Conjectures 15 and 16, p. 12, with the occurrence convention on p. 11](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=12).

## Formal claim

The pattern is XYYZ₁…ZqX with q ≥ 1. Under the printed convention distinct variables receive distinct nonempty words. The proof also handles nonerasing substitutions allowing coincident images, with a different terminal length.

See `Patterns.journal`, `Patterns.unrestricted`, `Patterns.obstruction_family`, `Patterns.cap_formula` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for extremal pattern avoidance, nonchalant algorithms and the two conjectures. Prior results on squarefree words, a separate finiteness question and patterns with one repeated variable differ from this family. No previous disproof of the paired assertions was located.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
