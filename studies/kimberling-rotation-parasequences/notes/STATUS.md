# Source and scope

C. Kimberling. Journal of Integer Sequences 25 (2022), Article 22.2.1. [Example 22, p. 10, read alongside Definition 16, p. 8, and the algorithm on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kimberling/kimber16.pdf#page=10).

## Formal claim

The example-based rule starts at 1 and alternates left then right, choosing the least unused compatible positive integer. At √2 the radius for m is at most 28m(m+2)+3. The literal equations and the displayed sample are checked separately.

See `Para.kimberling`, `Para.all_rotations`, `Para.literal_omits_three`, `Para.printed`, `Para.example21` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the journal sample, definition and algorithm, plus the previous search for corrections. Searching Kimberling, parasequences, fractional parts and the conjecture found no public correction or earlier full solution. The interpretation is supported by the terms in print, without confirmation of author intent.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
