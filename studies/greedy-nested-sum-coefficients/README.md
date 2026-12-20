# Greedy maximization of coefficients of nested partial sums

Every tie-breaking choice in Fried’s greedy algorithm produces a largest coefficient of x₁(x₁+x₂)⋯(x₁+⋯+xₙ). Local optimality under unit transfers is sufficient at fixed degree.

The extremum is over coefficients of the expanded polynomial. The algorithm always has an output. A separate calculation corrects the last candidate in the example on p. 11 to 385351680.

## Problem and status

Sela Fried. Journal of Integer Sequences 25 (2022), Article 22.4.2. [On the Coefficients of the Distinct Monomials in the Expansion of x1(x1+x2) … (x1+…+xn), p. 2 and §3, Question 2 and Algorithm 1, pp. 11–12](https://cs.uwaterloo.ca/journals/JIS/VOL25/Fried/fried3.pdf#page=2).

**Proved** · `unverified-novel`. Reviewed the source comparison and searched for Fried, greedy maximization and distinct monomial coefficients. No earlier proof for all tie choices surfaced. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Fried.lean) is the starting point for the formalization. The main results are `Fried.conjecture`, `Fried.all_best`, `Fried.local_global`, `Fried.correction`.

- [`Exchange.lean`](lean/Exchange.lean) Transfers one exponent unit to show a greedy step preserves maximality.
- [`Fried.lean`](lean/Fried.lean) Connects the algorithm's outputs to the greatest actual polynomial coefficient.
- [`Example.lean`](lean/Example.lean) Checks the four candidate scores in the printed example.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/greedy-nested-sum-coefficients
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
