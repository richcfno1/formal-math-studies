# Source and scope

J. Li. Journal of Integer Sequences 23 (2020), Article 20.1.3. [Conjecture 4, p. 3, restricted to the unimodality assertion](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.pdf#page=3).

## Formal claim

The formal statement uses the difference of two polynomial coefficients for every n and c and all positive largest parts. A maximum exists with weak increase before it and weak decrease after it. A separate prediction for the location of a maximum has already been refuted.

See `FixedParts.conjecture4_unimodal`, `FixedParts.li_log_concave`, `FixedParts.li_compositions`, `FixedParts.li_strong` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the Trureturing mode counterexample and its source record, which explicitly separates weak unimodality from the predicted location. Searches for Li, Conjecture 4, OEIS A180281 and largest-part unimodality yielded no previous proof of the weak assertion. The verdict applies only to that assertion.

- [Trureturing, Li’s fixed-length composition mode](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.html) The location prediction fails at a small parameter value. This leaves the unimodality assertion addressed here.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
