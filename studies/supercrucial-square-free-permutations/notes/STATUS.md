# Source and scope

I. Gent, S. Kitaev, A. Konovalov, S. Linton, P. Nightingale. Journal of Integer Sequences 18 (2015), Article 15.6.5. [Conjecture 10, Section 4, p. 16](https://cs.uwaterloo.ca/journals/JIS/VOL18/Kitaev/kitaev10.pdf#page=16).

## Formal claim

A square compares the relative orders of adjacent blocks of width at least two. The proof checks all insertion gaps, including gaps 2 and n−2. The arithmetic progression establishes unbounded lengths without classifying every attainable length.

See `Super.journal`, `Super.family`, `Super.all_insertions` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the original conjecture and searched for S-crucial square-free permutations. Valyuzhenich (DOI 10.1016/j.dam.2026.03.046) corrects the earlier four-position test and leaves the full problem open. Bicrucial constructions only handle the ends. No prior all-gap construction was found.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
