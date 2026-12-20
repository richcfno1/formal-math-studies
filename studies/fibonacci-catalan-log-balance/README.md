# Strict log-balancedness of the Fibonacci–Catalan convolution

The binomial convolution is strictly log-convex from index one and strictly log-concave after factorial normalization. A uniform estimate controls the normalized Turán difference for a two-parameter extension.

The first comparison uses indices 1, 2 and 3. The effective estimate for the scaled difference has error at most 100/n for n ≥ 50.

## Problem and status

K. Kowitz, F.-Z. Zhao. Journal of Integer Sequences 29 (2026), Article 26.5.8. [Conjecture 26, p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20).

**Proved** · `unverified-novel`. Reviewed the source and OEIS A277220 search record and searched for the authors, the sequence identifier and log-balancedness. No earlier resolution surfaced in the indexed results. Unindexed work remains possible. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/KowitzZhao.lean) is the starting point for the formalization. The main results are `CF.explicit_statement`, `CF.uniform_limit`, `CF.effective`.

- [`Window.lean`](lean/Window.lean) Bounds successive quotients by an invariant interval.
- [`KowitzZhao.lean`](lean/KowitzZhao.lean) Combines the prefix checks with the bounds for translated Catalan sequences and states both inequalities for the original sum.
- [`Uniform.lean`](lean/Uniform.lean) Transfers the residual estimate to the normalized difference and its uniform limit.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/fibonacci-catalan-log-balance
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
