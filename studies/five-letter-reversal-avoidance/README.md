# Five-letter avoidance of formulas with reversal

For every k ≥ 3 the formula ψₖ is avoidable on five letters. Ochem’s proposed morphism produces an avoiding infinite word exactly when its ternary source is square-free.

The result supplies a five-letter upper bound. It does not address the separate question whether four letters suffice.

## Problem and status

J. Currie, L. Mol, N. Rampersad. International Journal of Algebra and Computation 27 (2017), 477–493. [A family of formulas with reversal of high avoidability index, unnumbered upper-bound conjecture in §3, p. 9 of arXiv:1611.03535](https://doi.org/10.1142/S0218196717500242).

**Proved** · `unverified-novel`. Reviewed the source comparison and searched for five-letter avoidance, Ochem and reversal formulas. The recorded wording is from the author version because publisher PDF access failed. The original work covers multiples of three. No earlier general proof was located. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [P. Ochem, A family of formulas with reversal of arbitrarily high avoidability index, TCS 896 (2021), 168–170](https://doi.org/10.1016/j.tcs.2021.10.013) Proposes the morphism proved to work here.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Family.lean) is the starting point for the formalization. The main results are `Reversal.family`, `Reversal.ochem_iff`, `Reversal.source`.

- [`Transfer.lean`](lean/Transfer.lean) Recovers a source square from a suitably spaced repeated factor in the image.
- [`Family.lean`](lean/Family.lean) Specializes the morphism criterion and constructs an avoiding infinite word.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/five-letter-reversal-avoidance
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
