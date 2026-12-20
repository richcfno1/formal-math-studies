# Source and scope

Jan Snellman, Michael Paulsen. Journal of Integer Sequences 7 (2004), 04.1.3. [Enumeration of Concave Integer Partitions, unnumbered growth conjecture after (30) on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL7/Snellman/snellman2.pdf#page=9).

## Formal claim

Explicit two-sided bounds hold for n ≥ 16. The interpretation as a growth order fails, while the weaker exponent statement holds. The normalized leading constant is undetermined.

See `ConeCount.refuted`, `ConeCount.original_count`, `ConeCount.log_correction`, `ConeCount.divergence`, `ConeCount.weak_exponent`, `ConeCount.separation` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the wording after (30) and searched for growth estimates under concave partitions and integrally closed monomial ideals. The block decomposition and colength formula were already known. No earlier matching order surfaced in the consulted sources.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
