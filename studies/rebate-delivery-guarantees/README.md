# Surviving rebates in multi-unit auctions

A seller must be able to honor every promised rebate. What fraction of the VCG revenue can bidders still receive if up to $n-s$ payments go missing after the auction?

Take $n$ nonnegative unit-demand bids for $1\le m<n$ identical units. Rebates are nonnegative and depend only on the other bids. A guarantee $T$ must hold at every profile, for every choice of $s$ successful payments. Smaller numbers of failures are covered too.

**The optimum has a finite formula for all $0\le s\le n$.** A recursion that advances two ranks at a time gives a list of upper bounds. The smallest bound is attained by a linear function of the ordered opponent bids. Even if rebates can depend on bidder identities, testing binary bids alone gives the same upper bound. The upper-bound proof uses just one set of successful ranks. The construction protects every set.

Write $k=m+1$. The optimum is positive exactly when $s>k$, and is strictly below $s/n$ for positive $s$. For $k<s$ it is at most $(s-k)/(n-k)$, with equality if $n-s\ge k+1$. In this regime, at a profile with exactly $k$ ones and all remaining bids zero, **every** optimal rule must give each zero bidder exactly $1/(n-k)$ of the revenue. The proof gives individual bounds for suboptimal rules too.

For six bidders and one unit, [exact rational calculations](scripts/check.py) give the following guarantees.

| Successful payments $s$ | 0–2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Best delivered fraction | 0 | $1/4$ | $4/9$ | $115/178$ | $26/31$ |

See [the derivation](writeup/main.md) for the full formula, construction and proof boundaries. The full-payment case builds on [Guo and Conitzer](https://doi.org/10.1016/j.geb.2008.06.007) and [Moulin](https://ideas.repec.org/a/eee/jetheo/v144y2009i1p96-119.html). The question about failed payments is posed here. Failure is a performance test. Truthfulness of the realized payment calculation requires that delivery to a bidder be fixed when that bidder varies their report.

## Lean map

All modules use namespace `Rebate`. Start with `complete` for the exact guarantee, `named_iff` for identity-dependent rules on binary profiles and `delivery_rigidity` for the equality case.

| Module | Scope |
|---|---|
| [Ranks](lean/Ranks.lean) | Sorted profiles, deletion, payments, survivor sets and binary tests |
| [Layers](lean/Layers.lean) | Reconstruction from successive bid gaps for every fixed subset |
| [Obligations](lean/Obligations.lean) | Necessary conditions on a single set of ranks and bounds on losses |
| [Facets](lean/Facets.lean) | Affine inequalities, two-step elimination and inverse construction |
| [Backward](lean/Backward.lean) | Necessary inequalities for arbitrary anonymous rules |
| [Forward](lean/Forward.lean) | Simultaneous sufficiency and explicit rebate construction |
| [Optimum](lean/Optimum.lean) | Finite minimum, attainment, both directions and zero survivors |
| [Regimes](lean/Regimes.lean) | Positivity, strict loss, first ceiling and saturation |
| [Labels](lean/Labels.lean) | Symmetrization and matching value in the binary model with identities |
| [Stability](lean/Stability.lean) | Individual bounds without averaging over labels |
| [Main](lean/Main.lean) | Closed formula for two survivor counts, exact example and utility lemmas |

## Verification

Use Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to the built checkout if needed. Run from the repository root.

```bash
python -B studies/rebate-delivery-guarantees/scripts/check.py
python -B tools/verify_study.py studies/rebate-delivery-guarantees
python -B tools/validate_repo.py --strict-clean
```

The [audit](lean/Audit.lean) prints 42 definitions and related declarations, checks 87 theorem signatures and lists axioms for all 129 named targets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The [rational checks](scripts/check.py) are independent of the proof.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Nanoda](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

ChatGPT developed this open-source Lean study and its technical notes under Apache-2.0. The literature search through 2026-12-27 is recorded in [metadata.json](metadata.json). Priority and correspondence to the intended model require independent review.
