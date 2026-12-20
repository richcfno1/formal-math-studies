# Source and scope

J.-M. Sixdeniers, K. A. Penson, A. I. Solomon. Journal of Integer Sequences 4 (2001), 01.1.4. [Extended Bell and Stirling Numbers From Hypergeometric Exponentiation, conjecture between (49) and (50) on p. 7](https://cs.uwaterloo.ca/journals/JIS/VOL4/SIXDENIERS/bell.pdf#page=7).

## Formal claim

The source leaves the adaptation unspecified. Under the input denominator the single parameter 2 gives 5/2 at index two, whereas an explicit uniform adjustment works for all finite positive integral multisets. The unadjusted integrality classification for pairs does not extend here to all larger multisets.

See `ExtendedBell.refuted`, `ExtendedBell.pair_iff`, `ExtendedBell.adaptation`, `ExtendedBell.distinct_range`, `ExtendedBell.preserved_range`, `ExtendedBell.adaptation_range` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the wording on adapting the denominator and the examples in (3) and (51). Searches by author, hypergeometric exponentiation, A061683 and extended Bell integrality located special sequences but no earlier treatment of both readings in the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
