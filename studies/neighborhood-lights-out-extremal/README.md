# Dense always-winnable graphs for neighborhood Lights Out

A graph on 16 vertices with 107 edges is always winnable modulo 30030, exceeding the predicted maximum of 105. The error is unbounded in a family that also contradicts the proposed extremal structure.

A move increments the closed neighborhood modulo the modulus. Every initial labeling must admit a finite clearing sequence. The exact general edge maximum is left undetermined.

## Problem and status

L. Keough, D. B. Parker. Discussiones Mathematicae Graph Theory 44 (2024), 997–1021. [An extremal problem for the neighborhood Lights Out game, Conjecture 1, p. 998 (preprint Conjecture 1.1)](https://doi.org/10.7151/dmgt.2481).

**Disproved** · `unverified-novel`. Reviewed the archived source comparison and searched for Keough–Parker, even moduli, and extremal Lights Out graphs. Results restricted to binary labels do not settle this family. No prior refutation was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Lights.counterexample`, `Lights.count_false`, `Lights.shape_false`, `Lights.example16`, `Lights.unbounded`, `Lights.winnable_iff`.

- [`Game.lean`](lean/Game.lean) Proves equivalence between finite legal play and surjectivity of the change map.
- [`Gap.lean`](lean/Gap.lean) Establishes arbitrarily large deviations at even orders and moduli.
- [`Answer.lean`](lean/Answer.lean) Refutes both the edge count and the proposed structure.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/neighborhood-lights-out-extremal
```

The verifier treats Lean warnings as errors and replays all 9 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
