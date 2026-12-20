# Source and scope

Sergey Kitaev, Jeffrey Remmel, Mark Tiefenbruck. INTEGERS 15 (2015), A39. [Quadrant Marked Mesh Patterns in 132-Avoiding Permutations III, unnumbered conjecture before Theorem 11 on p. 14](https://math.colgate.edu/~integers/p39/p39.pdf#page=14).

## Formal claim

The source conjectures that a formula can be found and supplies no proposed general expression. The proof treats every nonnegative ℓ, separating the linear case n = ℓ + 3 from the general formula at n ≥ ℓ + 4. Shorter lengths give constant polynomials.

See `Quadrant.journal`, `Quadrant.distribution`, `Quadrant.exact_count`, `Quadrant.boundary`, `Quadrant.constant_range` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the question before Theorem 11 and searched for subsequent formulas and distribution identities. The paper gives ℓ = 1 and 2. Part II, Theorem 16, varies the third coordinate in a different family. No prior full solution was found in the sources checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
