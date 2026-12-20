# Singleton three-rainbow domination of P(6k,k)

For k congruent to 3 modulo 6, the minimum singleton three-rainbow weight lies between 6k + 3 and 6k + 6. Five consecutive columns must carry at least 33 units in total somewhere on the cycle.

Vertices can carry only an empty set or a single color, and the inner step is k as written in the conjecture. For k = 3 the resulting interval is [21,22]. The exact value in that case is left open.

## Problem and status

R. Erveš, J. Žerovnik. Symmetry 13 (2021), 1860. [On 3-Rainbow Domination Number of Generalized Petersen Graphs P(6k,k), Conjecture 1 on p. 10](https://mdpi-res.com/d_attachment/symmetry/symmetry-13-01860/article_deploy/symmetry-13-01860.pdf#page=10). [DOI 10.3390/sym13101860](https://doi.org/10.3390/sym13101860).

**Proved** · `unverified-novel`. Checked the named graph against the conjecture and searched for singleton three-rainbow bounds on P(6k,k). Theorem 2 of Symmetry 14 (2022), 2086 gives a strict lower bound above 6k in this class. No earlier proof of the entire interval surfaced in these searches. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Singleton.solution`, `Singleton.cluster`, `Singleton.eighteen`, `Singleton.lower`, `Singleton.upper`.

- [`Basis.lean`](lean/Basis.lean) Models the two cyclic strings of singleton labels and checks coverage color by color.
- [`Columns.lean`](lean/Columns.lean) Converts between vertex labels and a six-row column model while preserving weight.
- [`Long.lean`](lean/Long.lean) Controls how runs of compatible columns propagate around the twisted seam.
- [`Construction.lean`](lean/Construction.lean) Builds the upper-bound labelings, including a shorter construction for k = 3.
- [`Answer.lean`](lean/Answer.lean) Combines the bounds and extracts the five-column witness.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/singleton-three-rainbow-petersen
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
