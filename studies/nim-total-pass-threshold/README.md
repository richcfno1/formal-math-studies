# When a shared pass changes the losing nim-sum

For three piles the proposed losing-position rule works exactly at positive thresholds divisible by four. A criterion for arbitrary pass predicates also classifies the positive total thresholds for every pile count.

The conjecture is read with k positive. The empty position refutes the extra k = 0 convention if exhausted piles end play. The classification tests when the proposed rule works and does not provide a replacement formula at every other threshold.

## Problem and status

Ryohei Miyadera, Hikaru Manabe. INTEGERS 23 (2023), G3. [Restricted Nim with a Pass, Definition 4.1 and Conjecture 1 on p. 15](https://math.colgate.edu/~integers/xg3/xg3.pdf#page=15). [DOI 10.5281/zenodo.8099804](https://doi.org/10.5281/zenodo.8099804).

**Proved** · `unverified-novel`. Checked the total-stone threshold game and searched for the conjecture and later pass-Nim results. The three-move subtraction and reverse-mex results concern different rules. Citation-list queries in the source audit were rate-limited. No earlier answer to this threshold question was located. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Classification.lean) is the starting point for the formalization. The main results are `PassThreshold.conjecture_one`, `PassThreshold.classification`, `PassThreshold.zero_cutoff`, `PassThreshold.arbitrary_gate`.

- [`Moves.lean`](lean/Moves.lean) Defines ordinary pile reductions and a single shared pass in normal play.
- [`Game.lean`](lean/Game.lean) Derives the necessary and sufficient condition on the boundary of the allowed region.
- [`Classification.lean`](lean/Classification.lean) Classifies total thresholds by pile count and separates the zero cutoff.
- [`Gates.lean`](lean/Gates.lean) Extends the boundary test to arbitrary predicates on ordered pile lists.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/nim-total-pass-threshold
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
