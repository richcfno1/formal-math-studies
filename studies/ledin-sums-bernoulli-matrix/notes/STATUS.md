# Source and scope

A. G. Shannon, R. L. Ollerton. The Fibonacci Quarterly 59 (2021), 47–56. [A Note on Ledin’s Summation Problem, §6, Conjectures 1–5 on pp. 53–55](https://www.fq.math.ca/Papers/59-1/shannon04022020.pdf#page=7).

## Formal claim

The proof starts with the finite sums of iᵐFᵢ for nonnegative m and identifies both polynomial families and the constant sequence uniquely. Bernoulli numbers use the convention B₁ = 1/2. Matrix claims concern finite leading sections.

See `Ledin.journal`, `Ledin.identify`, `Ledin.integers`, `Ledin.inverse_entries`, `Ledin.matrix_inverse` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the five statements. Adegoke, arXiv:2108.04113, p. 24 discusses a direction for proof, and Dresden, INTEGERS 22, A105, reports numerical checks for the fifth claim. Searches for Ledin and Brousseau sums and Bernoulli coefficient identities found no prior complete proof in the material examined.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
