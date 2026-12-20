# Linear deletion distance to shuffle squares in ternary words

The worst-case deletion distance g(n,3) is Θ(n), giving a negative answer to the question whether it is o(n).

The maximization runs over ternary words of length n. Twins are disjoint increasing subsequences spelling the same word. The result gives the ternary order of growth without a sharp asymptotic constant.

## Problem and status

Ayush Basu, Andrzej Ruciński. Ars Mathematica Contemporanea 25 (2025), P3.08. [How far are ternary words from shuffle squares?, §4.3, Problem 4.1, first question on p. 8](https://doi.org/10.26493/1855-3974.3211.86d).

**Disproved** · `unverified-novel`. Reviewed the search record for Bukh–Zhou and work on nest-free graphs and checked web results on ternary twins, Basu–Ruciński and linear deletion distance. No prior linear lower bound for the ternary problem was located. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Twins.lean) is the starting point for the formalization. The main results are `Twins.theta`, `Twins.problem41_false`, `Twins.linear`.

- [`TwinsDef.lean`](lean/TwinsDef.lean) Requires strict support order and disjoint indices for the two copies.
- [`Distance.lean`](lean/Distance.lean) Relates deletions to twin length and proves an eventual linear lower bound.
- [`Twins.lean`](lean/Twins.lean) States the asymptotic order and refutes sublinearity.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/ternary-shuffle-square-distance
```

The verifier treats Lean warnings as errors and replays all 18 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
