# Extremal weights in Tagiuri index histograms

Distinct positive histogram weights are unbounded in two one-parameter families. One construction attains the exact maximum for a fully paired product and another uses a single substitution per copy.

The target is Hendel's unconditional 2018 statement. In the one-substitution family the auxiliary counts required by the 2019 theorem need not stay bounded. The construction leaves that conditional result intact.

## Problem and status

Russell Jay Hendel. The Fibonacci Quarterly 56 (2018), 142–152. [Towards Formulating a Tagiuri Generating Method Conjecture, Conjecture 5.1 on p. 148](https://www.fq.math.ca/Papers1/56-2/hendel01202018Mar1218.pdf#page=7).

**Disproved** · `unverified-novel`. Compared the 2018 question to the 2019 paper bearing the title Proof of the Tagiuri Histogram Conjecture. Theorem 15.1 there assumes additional bounded counts. Searches for the unconditional statement, TGM, TGIWS and histogram counterexamples located no earlier full disproof among the records checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [Russell Jay Hendel, Proof of the Tagiuri Histogram Conjecture, The Fibonacci Quarterly 57 (2019), Theorem 15.1](https://www.fq.math.ca/Papers1/57-5/hendel.pdf#page=10) A conditional result requiring additional bounds on three auxiliary counts.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `Tagiuri.journal`, `Tagiuri.sharp`, `Tagiuri.bridge`, `Tagiuri.nested`, `Tagiuri.no_bound`.

- [`Basis.lean`](lean/Basis.lean) Proves the substitution identity and its product expansion.
- [`Histogram.lean`](lean/Histogram.lean) Expresses the histogram weights in terms of pair contributions.
- [`Optimal.lean`](lean/Optimal.lean) Certifies that the fully paired construction attains the upper bound.
- [`Journal.lean`](lean/Journal.lean) Links the optimization to the published assertion.
- [`Nested.lean`](lean/Nested.lean) Gives a nested family with only one substitution per copy.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/tagiuri-histogram-weights
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
