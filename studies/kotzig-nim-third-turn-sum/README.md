# Winning openings in Kotzig’s Nim when two steps span a third of a circle

For a board of size 3(a + b), a step wins exactly when the reduced sum is even or its reduced length minus the other is 1 modulo 3. This proves the proposed first-player win.

The published claim supposes the two distances differ by a number indivisible by three. The opening rule covers all positive distances after division by their gcd. Play starts at a marked zero and forbids only repeated destinations.

## Problem and status

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjecture 4.17 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

**Proved** · `unverified-novel`. Checked the step-difference condition and searched for Conjecture 4.17 and the three-row board family. Liang's fixed-rule periodicity result does not give these opening values. Some full texts and citation lists were unavailable and no earlier full answer was located. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Result.lean) is the starting point for the formalization. The main results are `ThirdTurn.conjecture417`, `ThirdTurn.classification`, `ThirdTurn.openings`, `ThirdTurn.distinct`.

- [`Play.lean`](lean/Play.lean) Defines legal moves and recursive outcomes on the cyclic board.
- [`Rows.lean`](lean/Rows.lean) Tracks the row shift after a full circuit of the reduced board.
- [`Opening.lean`](lean/Opening.lean) Tests an opening through the three-row strategy.
- [`Pairing.lean`](lean/Pairing.lean) Handles the even reduced sum by paired replies.
- [`Result.lean`](lean/Result.lean) Combines both parity cases and restores the original distances.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/kotzig-nim-third-turn-sum
```

The verifier treats Lean warnings as errors and replays all 7 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
