# Source and scope

Clark Kimberling, John E. Brown. Journal of Integer Sequences 7 (2004), 04.1.6. [Partial Complements and Transposable Dispersions, Conjecture 5.5 on p. 21 and auxiliary Conjectures 5.1–5.4 on p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21).

## Formal claim

Inputs are strictly increasing sequences starting at one that omit infinitely many positive integers. The main verdict concerns Conjecture 5.5. The treatment of the auxiliary statements proves 5.1, refutes 5.2–5.4 and uses the left-limit convention of (25).

See `Dispersion.convergence`, `Dispersion.fixed_iff`, `Dispersion.conjecture51`, `Dispersion.conjecture52`, `Dispersion.conjecture53`, `Dispersion.conjecture54` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the conjectures and the left-limit convention. Searches for partial complements, convergence, rank arrays and transposable dispersions located the original rank cycles and sequence records. No earlier complete convergence proof was identified in the material checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
