# Source and scope

Ryohei Miyadera, Hikaru Manabe. INTEGERS 23 (2023), G3. [Restricted Nim with a Pass, Definition 4.1 and Conjecture 1 on p. 15](https://math.colgate.edu/~integers/xg3/xg3.pdf#page=15). [DOI 10.5281/zenodo.8099804](https://doi.org/10.5281/zenodo.8099804).

## Formal claim

The conjecture is read with k positive. The empty position refutes the extra k = 0 convention if exhausted piles end play. The classification tests when the proposed rule works and does not provide a replacement formula at every other threshold.

See `PassThreshold.conjecture_one`, `PassThreshold.classification`, `PassThreshold.zero_cutoff`, `PassThreshold.arbitrary_gate` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the total-stone threshold game and searched for the conjecture and later pass-Nim results. The three-move subtraction and reverse-mex results concern different rules. Citation-list queries in the source audit were rate-limited. No earlier answer to this threshold question was located.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
