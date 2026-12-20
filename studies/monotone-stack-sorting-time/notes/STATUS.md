# Source and scope

J. Mi, J. Xu, J. Yang. Enumerative Combinatorics and Applications 5:3 (2025), S2R22. [Conjecture 4.1, p. 4](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A22.pdf#page=4). [DOI 10.54550/ECA2025V5S3R22](https://doi.org/10.54550/ECA2025V5S3R22).

## Formal claim

A pass uses the greedy rule for a stack constrained to remain monotone. The sorting time is the first iterate reaching the identity. The composite map in Conjecture 5.2 is a separate problem.

See `MonoStack.conjecture_4_1`, `MonoStack.journal`, `MonoStack.attained` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the journal statement, prior attainment examples, Crossref and OpenAlex records, and the Trureturing entry concerning the separate composite map in Conjecture 5.2. No prior proof of the maximal sorting time was found.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
