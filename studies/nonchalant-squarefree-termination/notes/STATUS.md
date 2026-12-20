# Source and scope

J. Grytczuk, H. Kordulewski, B. Pawlik. Journal of Integer Sequences 24 (2021), Article 21.8.7. [Conjecture 11, p. 9, and the related Conjecture 10, p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL24/Grytczuk/grytczuk7.pdf#page=9).

## Formal claim

The rightmost legal gap is chosen first, then the least successful letter. All gaps count for termination and only interior gaps count for the extension bound. The construction disproves Conjecture 11 and proves Conjecture 10.

See `Nonchalant.refute11`, `Nonchalant.stopping_family`, `Nonchalant.prove10`, `Nonchalant.all_lengths` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Searched for nonchalant squarefree extension, the authors and both conjecture numbers. Reviewed the recorded journal and preprint comparison and the search for previous finite-run counterexamples. No earlier resolution surfaced. The earlier ProbXiv screen was limited to indexed results.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
