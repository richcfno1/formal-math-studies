# Source and scope

Sela Fried. Journal of Integer Sequences 25 (2022), Article 22.4.2. [On the Coefficients of the Distinct Monomials in the Expansion of x1(x1+x2) … (x1+…+xn), p. 2 and §3, Question 2 and Algorithm 1, pp. 11–12](https://cs.uwaterloo.ca/journals/JIS/VOL25/Fried/fried3.pdf#page=2).

## Formal claim

The extremum is over coefficients of the expanded polynomial. The algorithm always has an output. A separate calculation corrects the last candidate in the example on p. 11 to 385351680.

See `Fried.conjecture`, `Fried.all_best`, `Fried.local_global`, `Fried.correction` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source comparison and searched for Fried, greedy maximization and distinct monomial coefficients. No earlier proof for all tie choices surfaced. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
