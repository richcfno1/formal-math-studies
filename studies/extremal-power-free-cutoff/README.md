# A uniform exponent bound for extremal power-free words

Threshold 12 suffices to exclude extremal power-free words on every alphabet of size at least two. At thresholds at least 4k+8 a length-N word has at most ⌊N/k⌋ distinct unsuccessful extensions.

Ordinary and strict thresholds are both allowed. The extension count distinguishes output words, so multiple insertions producing the same output count once. The uniform cutoff need not be optimal.

## Problem and status

L. Mol, N. Rampersad, J. Shallit. Electronic Journal of Combinatorics 27(4) (2020), P4.42. [Conjecture 26, p. 13, including the binary specialization in Conjecture 5, p. 3](https://doi.org/10.37236/9703).

**Proved** · `unverified-novel`. Reviewed the journal and arXiv:2006.10152 references and searched the authors, extremal beta-free words and Conjecture 26. Results on fixed square avoidance or prescribed sparse insertions use different threshold hypotheses. No prior proof of the uniform upper-threshold assertion was found. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Powers.lean) is the starting point for the formalization. The main results are `Powers.prove26`, `Powers.prove5`, `Powers.cutoff`, `Powers.many_extensions`, `Powers.failed_bound`.

- [`Threshold.lean`](lean/Threshold.lean) Defines the comparison of ordinary and strict thresholds and the corresponding power avoidance predicates.
- [`Counting.lean`](lean/Counting.lean) Counts extension words and bounds the set of failures.
- [`Powers.lean`](lean/Powers.lean) Derives the uniform cutoff and both quantified statements.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/extremal-power-free-cutoff
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
