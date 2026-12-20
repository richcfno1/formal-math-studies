# Source and scope

Karl Dilcher, Larry Ericksen. Journal of Integer Sequences 22 (2019), Article 19.3.2. [Polynomial Analogues of Restricted b-ary Partition Functions, pp. 19–20, conjecture before Example 24, equations (66) and (70)](https://cs.uwaterloo.ca/journals/JIS/VOL22/Dilcher/dilcher44.pdf#page=20).

## Formal claim

The study treats indexed summands and actual coefficient sums on the right of (66). The prefix optimization concerns preselected tests. The generating-function identity itself is assumed as context.

See `PartialSums.dilcherEricksen`, `PartialSums.indexed_iff`, `PartialSums.singleEntry`, `PartialSums.parameterClassification`, `PartialSums.schedule_iff` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the archived source analysis and searched for the authors, restricted b-ary partitions and partial sums. The carry criterion is classical (Dickson, Lemma 22 in the source). No earlier full classification was located. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
