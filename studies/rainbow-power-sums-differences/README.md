# An unbounded gap between sum and difference rainbow numbers

For prime p ≥ 7 and positive k divisible by p−1, the rainbow numbers for x−y=zᵏ and x+y=zᵏ are respectively 3 and 2+⌊(p+1)/4⌋. Their gap is unbounded.

Colorings use every declared color. The result evaluates both thresholds for the stated exponent family and makes no general classification for arbitrary exponents.

## Problem and status

K. Ansaldi, G. Cowley, E. Green, K. Kim, J. Rapp. INTEGERS 24 (2024), A105. [Rainbow-Free Colorings and Rainbow Numbers for x-y=z^k, unnumbered conjecture on p. 16, definitions on pp. 1–2](https://doi.org/10.5281/zenodo.14339876).

**Disproved** · `unverified-novel`. Checked the archived comparison and searched for the authors and equality of sum and difference rainbow numbers. The difference side is treated in the source. No earlier resolution of the equality question was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Ansaldi.lean) is the starting point for the formalization. The main results are `Rainbow.refutation`, `Rainbow.power_numbers`, `Rainbow.unbounded`.

- [`Plateau.lean`](lean/Plateau.lean) Evaluates the difference threshold for the two-valued map on a cyclic group.
- [`Ansaldi.lean`](lean/Ansaldi.lean) Transfers the thresholds to power maps and constructs arbitrarily large gaps.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/rainbow-power-sums-differences
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
