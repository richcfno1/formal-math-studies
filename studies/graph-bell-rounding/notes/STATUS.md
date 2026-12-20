# Source and scope

B. Duncan, R. Peele. Journal of Integer Sequences 12 (2009), Article 09.7.1. [Definition 4.1, p. 9, and Conjecture 4.1, p. 10](https://cs.uwaterloo.ca/journals/JIS/VOL12/Peele/peele5.pdf#page=10).

## Formal claim

The count uses partitions into independent sets. The inequality excludes any tie convention for nearest integers, even with a new parameter pair for each window. Only k = 3 is needed to refute the universal statement.

See `GraphBell.duncanPeele`, `GraphBell.kThree`, `GraphBell.everyNine`, `GraphBell.resolution`, `GraphBell.recurrence` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed OEIS A276720 and indexed ProbXiv discussion of a recurrence-based interpretation. Searching for Duncan, Peele and quasigeometric graph Bell numbers yielded no prior disproof of nearest-integer rounding. The full ProbXiv page was inaccessible during this review.

- [OEIS A276720, partitions with blocks spanning at most four consecutive positions](https://oeis.org/A276720) The generating function and recurrence are known. This formalization derives the recurrence from the graph definition before analyzing the rounding error.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
