# A formal classification of regular base-five Kaprekar cycles

Regular cyclic digit counts correspond to partitions of an odd integer into three distinct positive parts. This formal reproof includes the odd-width primitive criterion, period bounds and enumeration of cyclic members.

Regularity requires positive counts for every digit and more fours than zeros, with exactly one zero in the primitive case. The formal treatment connects integer dynamics to digit counts at fixed width. It counts cyclic members separately from their periods.

## Problem and status

Anthony Kay, Katrina Downes-Ward. Journal of Integer Sequences 25 (2022), 22.6.7. [Fixed Points and Cycles of the Kaprekar Transformation: 1. Odd Bases, conjecture before Theorem 15 on p. 20 with (19)–(20) on p. 18](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kay/kay5.pdf#page=20).

**Proved** · `reproof`. Checked Kay and Downes-Ward against Guo's public manuscript of 15 December 2026. Corollary 8 on p. 5 explicitly settles this conjecture. Theorem 2 and the later counting and period results also overlap the formalization. The earlier search had missed this manuscript. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [Junren Guo, Tripartite Partitions and Periods of Regular Kaprekar Cycles in Base 5, Figshare v2, 15 December 2026](https://doi.org/10.6084/m9.figshare.35328643.v2) Theorem 2 gives the partition classification. Corollary 8 on p. 5 explicitly resolves the Kay–Downes-Ward conjecture. The manuscript also addresses periods and enumeration.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Kay.lean) is the starting point for the formalization. The main results are `Kaprekar.conjecture`, `Kaprekar.converse`, `Kaprekar.primitive_iff`, `Kaprekar.all_regular`, `Kaprekar.sharp_length`, `Kaprekar.count_members`.

- [`Digits.lean`](lean/Digits.lean) Relates the sorted digits and subtraction to integer values at fixed width.
- [`Doubling.lean`](lean/Doubling.lean) Models the action on triples by modular doubling.
- [`Classification.lean`](lean/Classification.lean) Classifies regular cyclic indices by parity descent.
- [`Kay.lean`](lean/Kay.lean) Proves the primitive criterion in both directions and gives period bounds.
- [`Enumeration.lean`](lean/Enumeration.lean) Counts the cyclic members at each width and zero multiplicity.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/base-five-regular-kaprekar-cycles
```

The verifier treats Lean warnings as errors and replays all 20 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
