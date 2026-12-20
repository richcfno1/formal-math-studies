# Uniform factor frequencies of the Thue–Morse word in base 3/2

Every finite binary word has a rational limiting frequency, invariant under reversal and complementation. Frequencies also exist along every arithmetic progression of positive step.

Occurrences may overlap and use the parity of the unscaled base-3/2 digit sum. The frequencies of 00, 01, 10 and 11 are 1/10, 4/10, 4/10 and 1/10. The theorem concerns this word and its even subsequence.

## Problem and status

F. M. Dekking. Journal of Integer Sequences 26 (2023), Article 23.2.3. [Conjectures 7–9, pp. 3–4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Dekking/dek25.pdf#page=3).

**Proved** · `unverified-novel`. Searched for Dekking, base 3/2, Thue–Morse and factor frequencies. Cassaigne, Espinoza, Rigo and Stipulanti (arXiv:2602.21895) establish single-symbol frequencies and language symmetries. The reviewed version reports pair frequencies experimentally. No full solution for arbitrary factors was located. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjectures.lean) is the starting point for the formalization. The main results are `SQ.conjecture7`, `SQ.conjecture8`, `SQ.conjecture9`, `SQ.arithmetic`.

- [`Contraction.lean`](lean/Contraction.lean) Bounds signed sums simultaneously on arithmetic progressions.
- [`Uniform.lean`](lean/Uniform.lean) Establishes convergence uniformly in the sampling shift.
- [`Denominators.lean`](lean/Denominators.lean) Produces common denominators for factor frequencies on progressions.
- [`Conjectures.lean`](lean/Conjectures.lean) Specializes the limits to Dekking’s word and proves the pair frequencies and symmetries.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/sesquinary-factor-frequencies
```

The verifier treats Lean warnings as errors and replays all 17 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
