# Source and scope

L. Keough, D. B. Parker. Discussiones Mathematicae Graph Theory 44 (2024), 997–1021. [An extremal problem for the neighborhood Lights Out game, Conjecture 1, p. 998 (preprint Conjecture 1.1)](https://doi.org/10.7151/dmgt.2481).

## Formal claim

A move increments the closed neighborhood modulo the modulus. Every initial labeling must admit a finite clearing sequence. The exact general edge maximum is left undetermined.

See `Lights.counterexample`, `Lights.count_false`, `Lights.shape_false`, `Lights.example16`, `Lights.unbounded`, `Lights.winnable_iff` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the archived source comparison and searched for Keough–Parker, even moduli, and extremal Lights Out graphs. Results restricted to binary labels do not settle this family. No prior refutation was found. The catalog had no matching study. The search cannot establish priority.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
