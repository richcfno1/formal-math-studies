# Eternal domination on trees and the order of play

Under online play the proposed implication from static and eternal equality to half-radius equality holds exactly for even radii. A schedule allowed to use future attacks defeats the implication at every radius k ≥ 2.

The conjecture asks about k > 2 on finite trees, using floor(k/2). The online characterization allows no knowledge of future attacks. The alternative gives a separate response schedule to each complete list.

## Problem and status

A. Clow, C. van Bommel. Ars Combinatoria 163 (2025), 29–49. [Eternal Distance-2 Domination in Trees, Conjecture 8.2 on p. 47, definition on p. 31](https://doi.org/10.61091/ars163-03).

**Disproved-with-nuance** · `unverified-novel`. Reviewed the archived definition comparison and searched for Clow–van Bommel, tree domination and Conjecture 8.2. The online model in Cox–Meger–Messinger is distinguished from the printed list quantifiers. No prior full classification was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Guards.counterexample`, `Guards.game_counterexample`, `Guards.literal_failure`, `Guards.online_iff`, `Guards.partition_iff`, `Guards.Uneven.unbounded`.

- [`Answer.lean`](lean/Answer.lean) Proves the parity criterion for online play and disproves both universal statements.
- [`Equality.lean`](lean/Equality.lean) Characterizes online equality through a partition at separated centers.
- [`Unbounded.lean`](lean/Unbounded.lean) Shows the half-radius ratio is unbounded under advance knowledge of attacks.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/eternal-tree-domination
```

The verifier treats Lean warnings as errors and replays all 14 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
