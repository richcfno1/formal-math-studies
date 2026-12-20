# Minimum critical exponent of balanced infinite words

For every d ≥ 11 the minimum critical exponent of a balanced infinite word on d letters is (d−1)/(d−2). The construction covers all odd d ≥ 13 as well as the earlier cases.

The minimum is attained. Every optimal word uses each letter in every suffix, and a finite factor attains the ratio using its least period. At d = 11 the formula gives 10/9.

## Problem and status

L. Dvořáková, E. Pelantová, D. Opočenská, A. M. Shur. Theoretical Computer Science 922 (2022), 158–169. [Conjecture 25, p. 17 of the author version](https://arxiv.org/pdf/2112.02854#page=17). [DOI 10.1016/j.tcs.2022.04.021](https://doi.org/10.1016/j.tcs.2022.04.021).

**Proved** · `unverified-novel`. Reviewed the author version, the publisher abstract and follow-up work on minimal critical exponents and balanced sequences. The 2025 account cited in the note identifies the odd cases from 13 as outstanding. No general solution was found in the records reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Balance.answer`, `Balance.endpoint`, `Balance.full_endpoint`.

- [`Model.lean`](lean/Model.lean) Defines balance and exponents using finite factors.
- [`Clock.lean`](lean/Clock.lean) Controls the counts in the underlying mechanical word.
- [`Chain.lean`](lean/Chain.lean) Organizes the induction over lengths.
- [`Answer.lean`](lean/Answer.lean) Combines the universal lower bound, witnesses and endpoint properties.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/balanced-critical-exponent
```

The verifier treats Lean warnings as errors and replays all 27 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
