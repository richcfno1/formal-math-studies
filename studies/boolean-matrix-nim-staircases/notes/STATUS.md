# Source and scope

Stephen J. Curran, Stephen C. Locke, Richard M. Low. INTEGERS 23 (2023), G4. [A Variant of Nim Played on Boolean Matrices, Conjecture 1 on p. 4](https://math.colgate.edu/~integers/xg4/xg4.pdf#page=4). [DOI 10.5281/zenodo.8174520](https://doi.org/10.5281/zenodo.8174520).

## Formal claim

A legal move deletes a row or column containing a one in the remaining matrix. The conjecture applies to even sizes n ≥ 2 with the diagonal included. Uniqueness concerns fixed same-side pairings and does not classify every winning strategy or the odd-order values.

See `MatrixNim.conjecture_one`, `MatrixNim.local_iff`, `MatrixNim.ferrers_criterion`, `MatrixNim.unique_defense`, `MatrixNim.trim_value` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the game rules, Remark 1 and Conjecture 1. Searches by title, Boolean matrix deletion and staircase Grundy values found no prior general solution. The source audit records limited coverage and a rate-limited citation request.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
