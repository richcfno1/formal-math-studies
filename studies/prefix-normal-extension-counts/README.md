# Reconstruction of prefix normal words from extension counts

Any two distinct binary prefix normal words starting with one admit different numbers of prefix-normal right extensions at some positive length. This distinguishes words even when their original lengths differ.

Counts include every admissible right extension of each length without any weight restriction. This concerns reconstructing individual words and is independent of the proportion that fail a one-letter extension.

## Problem and status

P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey, J. Sawada. Theoretical Computer Science 659 (2017), 1–13. [On prefix normal words and prefix normal forms, Definition 5 and Conjecture 18, pp. 11–12 of arXiv:1611.09017](https://doi.org/10.1016/j.tcs.2016.10.015).

**Proved** · `unverified-novel`. Reviewed the author-version record and searched for Conjecture 18 and prefix normal extension counts. Lemma 17 distinguishes languages. Greedy extensions appear in Cicalese–Lipták–Rossi. No prior proof for the count sequences was located. Citation coverage was incomplete. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjecture18.lean) is the starting point for the formalization. The main results are `Prefix.conjecture18`, `Prefix.Same.unique`, `Prefix.Barrier.separate`.

- [`Rigidity.lean`](lean/Rigidity.lean) Uses counting bounds to separate candidates with an obstruction to equality of their extension counts.
- [`Conjecture18.lean`](lean/Conjecture18.lean) Shows equal count sequences force equal lengths and identical words.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/prefix-normal-extension-counts
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
