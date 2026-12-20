# Vanishing proportion of extension-critical prefix normal words

Among binary prefix normal words of length n, the proportion that lose prefix normality when a one is appended tends to zero. It is at most 20n^(−1/8) for all sufficiently large n.

The numerator counts length-n words before extension, with append-at-right by one. Prefix normality compares every contiguous factor to the prefix with the same length.

## Problem and status

P. Burcsi, G. Fici, Zs. Lipták, F. Ruskey, J. Sawada. Theoretical Computer Science 659 (2017), 1–13. [On prefix normal words and prefix normal forms, §4.4, conjecture after Lemma 22, p. 13 of arXiv:1611.09017](https://doi.org/10.1016/j.tcs.2016.10.015).

**Proved** · `unverified-novel`. Reviewed the author-version comparison and web results on extension-critical prefix normal words. Balister–Gerke estimate total counts. No earlier proof of convergence for the individual lengths was identified. Citation coverage was incomplete. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

- [P. Balister and S. Gerke, The asymptotic number of prefix normal words, TCS 784 (2019), 75–80](https://doi.org/10.1016/j.tcs.2019.03.036) The bias construction informs a self-contained weaker density estimate here.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Limit.lean) is the starting point for the formalization. The main results are `PN.limit_zero`, `PN.eighth_power`, `PN.density`.

- [`Word.lean`](lean/Word.lean) Defines prefix normality, critical extension and the word counts.
- [`Density.lean`](lean/Density.lean) Supplies the lower density estimate for the denominator.
- [`Limit.lean`](lean/Limit.lean) Combines the estimates into the eighth-power inequality and convergence.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/extension-critical-prefix-normal-words
```

The verifier treats Lean warnings as errors and replays all 17 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
