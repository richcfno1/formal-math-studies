# Denominators and parameter recovery for extended Bell numbers

The input normalization distinguishes all parameter multisets but can yield fractions. A common weight-dependent adjustment gives integers and preserves parameter recovery even from the unordered set of values.

The source leaves the adaptation unspecified. Under the input denominator the single parameter 2 gives 5/2 at index two, whereas an explicit uniform adjustment works for all finite positive integral multisets. The unadjusted integrality classification for pairs does not extend here to all larger multisets.

## Problem and status

J.-M. Sixdeniers, K. A. Penson, A. I. Solomon. Journal of Integer Sequences 4 (2001), 01.1.4. [Extended Bell and Stirling Numbers From Hypergeometric Exponentiation, conjecture between (49) and (50) on p. 7](https://cs.uwaterloo.ca/journals/JIS/VOL4/SIXDENIERS/bell.pdf#page=7).

**Nuanced** · `unverified-novel`. Checked the wording on adapting the denominator and the examples in (3) and (51). Searches by author, hypergeometric exponentiation, A061683 and extended Bell integrality located special sequences but no earlier treatment of both readings in the sources checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Sixdeniers.lean) is the starting point for the formalization. The main results are `ExtendedBell.refuted`, `ExtendedBell.pair_iff`, `ExtendedBell.adaptation`, `ExtendedBell.distinct_range`, `ExtendedBell.preserved_range`, `ExtendedBell.adaptation_range`.

- [`Hyper.lean`](lean/Hyper.lean) Derives the recurrence by differentiating the defining formal series.
- [`Sixdeniers.lean`](lean/Sixdeniers.lean) Disproves universal integrality under the input normalization and constructs a rule preserving the examples.
- [`Normalizer.lean`](lean/Normalizer.lean) Supplies a weight-dependent multiplier and proves integrality and injectivity.
- [`Ranges.lean`](lean/Ranges.lean) Recovers the parameter multiset from unordered ranges in all three normalizations.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/extended-bell-denominators
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
