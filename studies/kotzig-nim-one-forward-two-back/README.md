# Kotzig’s Nim with one step forward or two steps back

With steps +1 and −2 the second player wins exactly for orders congruent to 3, 7 or 8 modulo 10. The reflection, winning openings and least eventual period follow as well.

Play starts with vertex zero already visited, permits passing over visited vertices and forbids landing on them. The two numbered claims are reflections of the same normal-play game. The least eventual period is ten.

## Problem and status

Xin Lu Tan, Mark Daniel Ward. INTEGERS 14 (2014), G06. [On Kotzig’s Nim, Conjectures 4.20 and 4.21 on p. 25](https://math.colgate.edu/~integers/og6/og6.pdf#page=25).

**Proved** · `unverified-novel`. Checked the journal statements and searched for the two residue classifications. Arun's indexed preview and Liang's account describe partial progress. Some full texts and citation lists were unavailable. No prior complete residue formula was identified in the accessible material. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [Srinivas Arun, Geography, Kotzig’s Nim, and variants, Theoretical Computer Science 1023 (2025), 114957](https://doi.org/10.1016/j.tcs.2024.114957) The indexed description records reflection and partial progress on Conjecture 4.21. The full publisher text was unavailable in the source audit.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Outcome.lean) is the starting point for the formalization. The main results are `Kotzig.conjecture420`, `Kotzig.conjecture421`, `Kotzig.periods`, `Kotzig.first_clockwise`, `Kotzig.first_back`.

- [`Ring.lean`](lean/Ring.lean) Defines the labeled game and relative word moves.
- [`Coordinates.lean`](lean/Coordinates.lean) Proves equivalence of the two views and invariance under reflection.
- [`Residue.lean`](lean/Residue.lean) Classifies the word families and derives the residue rule.
- [`Outcome.lean`](lean/Outcome.lean) Proves both conjectures, the period and the winning openings.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/kotzig-nim-one-forward-two-back
```

The verifier treats Lean warnings as errors and replays all 5 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
