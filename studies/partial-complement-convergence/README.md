# Convergence of partial complements and transposable dispersions

Even iterates converge coordinatewise to a rank sequence or a left limit of rank sequences. The proof bounds stabilization time, identifies the odd limit and classifies the fixed points of the second iterate.

Inputs are strictly increasing sequences starting at one that omit infinitely many positive integers. The main verdict concerns Conjecture 5.5. The treatment of the auxiliary statements proves 5.1, refutes 5.2–5.4 and uses the left-limit convention of (25).

## Problem and status

Clark Kimberling, John E. Brown. Journal of Integer Sequences 7 (2004), 04.1.6. [Partial Complements and Transposable Dispersions, Conjecture 5.5 on p. 21 and auxiliary Conjectures 5.1–5.4 on p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL7/Kimberling/kimber67.pdf#page=21).

**Proved** · `unverified-novel`. Checked the conjectures and the left-limit convention. Searches for partial complements, convergence, rank arrays and transposable dispersions located the original rank cycles and sequence records. No earlier complete convergence proof was identified in the material checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Convergence.lean) is the starting point for the formalization. The main results are `Dispersion.convergence`, `Dispersion.fixed_iff`, `Dispersion.conjecture51`, `Dispersion.conjecture52`, `Dispersion.conjecture53`, `Dispersion.conjecture54`.

- [`Rank.lean`](lean/Rank.lean) Proves the reciprocal action on rank sequences and their left limits.
- [`Prefix.lean`](lean/Prefix.lean) Controls stabilization and rigidity of finite prefixes.
- [`Convergence.lean`](lean/Convergence.lean) Identifies both limits and the fixed points of the second iterate.
- [`Brown.lean`](lean/Brown.lean) Checks the four auxiliary conjectures and supplies corrected statements.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/partial-complement-convergence
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
