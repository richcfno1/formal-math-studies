# Source and scope

Paul Barry. Journal of Integer Sequences 16 (2013), Article 13.9.6. [General Eulerian Polynomials as Moments Using Exponential Riordan Arrays, conjecture at the end of Example 18, p. 11, using Theorem 14 on p. 8](https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry4/barry271.pdf#page=11).

## Formal claim

The input uses (α,β,d) = (r,1,1). The row identity applies to real r, with the integer-power generating-function statement for r+1 a natural number. The other conjecture in Section 3 is separate.

See `EulerGamma.barry`, `EulerGamma.finalGF`, `EulerGamma.gammaExpansion`, `EulerGamma.rising_iff`, `EulerGamma.positive_iff` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the archived source and sequence comparisons and searched for Barry, Example 18, inverse binomial transforms and Pascal-like arrays. No resolution of this specific conjecture was identified. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
