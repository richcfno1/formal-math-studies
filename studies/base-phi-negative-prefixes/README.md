# Lucas gaps for negative prefixes in base phi

For every nonempty admissible word after the radix point, the occurrence set has Dekking’s prescribed single or three-arm form with Lucas gaps. The proof covers both positive integers and integers starting at two.

Admissible words have no adjacent ones. Negative digits are padded with zeros beyond the finite expansion, as required to include 2, 3 and 4 for prefix 010. The two starting-index conventions are proved separately.

## Problem and status

F. Michel Dekking. INTEGERS 24 (2024), A24. [The Structure of Base Phi Expansions, unnumbered conjecture on p. 27, with Proposition 3 on p. 26](https://doi.org/10.5281/zenodo.10821672).

**Proved** · `unverified-novel`. Reviewed Dekking’s examples and searched for Lucas gaps and negative prefixes. The trureturing dossier distinguishes its strict-depth proof from the two padded questions. No earlier solution of the padded versions was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [trureturing, Classify negative base-phi prefix occurrence sequences, release 8f61e708e239](https://www.trureturing.org/research/base-phi-negative-prefix-trident/) The existing Lean result imposes a last-nonzero-digit depth condition that excludes some padded occurrences.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Dekking.lean) is the starting point for the formalization. The main results are `Phi.dekking`, `Phi.positive_dekking`, `Phi.scope`, `Phi.classification`.

- [`Trace.lean`](lean/Trace.lean) Recognizes valid expansions through the conjugate coordinate and trace.
- [`Dekking.lean`](lean/Dekking.lean) Derives the occurrence classification for the two padded domains and checks admissibility.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/base-phi-negative-prefixes
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
