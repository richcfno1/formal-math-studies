# The repetition spectrum of the Thue–Morse word in base 3/2

The base-3/2 digit-parity word has critical exponent five. The proof classifies all thirteen square periods and gives two-sided bounds on long-shift matches.

The word uses the parity of digits weighted positionally by powers of 3/2 as in Dekking’s equation (1). Exponent uses the least positive period of each nonempty factor. A length-15 factor at index 18 attains the bound.

## Problem and status

F. M. Dekking. Journal of Integer Sequences 26 (2023), Article 23.2.3. [Conjecture 10 (attributed to Jeffrey Shallit), p. 4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=4).

**Proved** · `unverified-novel`. Searched for Shallit, Dekking, sesquinary Thue–Morse and critical exponent, and reviewed the recorded comparison with OEIS A357448 and arXiv:2602.21895. The frequency results concern a separate question. No prior solution to the exponent problem was located in these searches. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Critical.lean) is the starting point for the formalization. The main results are `SQ.conjecture`, `SQ.square_classification`, `SQ.sharp_scales`.

- [`Digits.lean`](lean/Digits.lean) Relates the positional expansion to the digit-parity word.
- [`Critical.lean`](lean/Critical.lean) Bounds all factor exponents and constructs the fifth power attaining the critical exponent.
- [`Powers.lean`](lean/Powers.lean) Classifies which block lengths admit squares and higher integer powers.
- [`Scales.lean`](lean/Scales.lean) Bounds the maximum match length across scales.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/sesquinary-critical-exponent
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
