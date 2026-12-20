# Grundy values in Kotzig’s Nim with three steps forward or one back

On m + 1 vertices with m > 3, the initial player loses exactly when m is 2 modulo 4. A certified 722-state automaton gives Grundy values for both openings and every reachable position.

The clockwise moves 3 and m on m + 1 vertices represent +3 and −1. The result applies to normal play from a marked zero. At m = 6 both openings have value two, an exception in the value formula that leaves the win-loss rule unchanged.

## Problem and status

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.18 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

**Proved** · `unverified-novel`. Checked the conjecture and Remark 4.19 for odd m. Liang's arXiv:2608.13273 studies fixed positive clockwise steps and a related local consistency method. Searches for the varying clockwise distance m found no full solution among accessible sources. Some full texts and citation lists were unavailable. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Result.lean) is the starting point for the formalization. The main results are `Backward.conjecture418`, `Backward.openings`, `Backward.all_positions`, `Backward.arbitrary_board`, `Backward.several`.

- [`Game.lean`](lean/Game.lean) Relates loss to Grundy value zero on the original numbered board.
- [`Machine.lean`](lean/Machine.lean) Describes the finite-state evaluator and its local consistency tests.
- [`Sound.lean`](lean/Sound.lean) Lifts the finite checks to words of arbitrary length.
- [`Result.lean`](lean/Result.lean) Gives the outcome and Grundy values after legal play.
- [`Several.lean`](lean/Several.lean) Characterizes losing sums of independent boards.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/kotzig-nim-three-forward-one-back
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
