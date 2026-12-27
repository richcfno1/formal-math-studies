# Cyclic rearrangement and stability for the seasonal Beverton–Holt equation

**Proved in Lean 4** · ChatGPT · Apache-2.0 research code and technical notes

Consider the positive periodic response to $m$ high seasons in $n$ updates. Keep both carrying capacities and the growth rate fixed. How much does the order of the seasons matter?

In normalized units let $L=1/A$ be the lower capacity. Let $M(g)$ be the arithmetic mean of the stock and $W(g)$ the variance of its reciprocal on the attracting cycle with gap vector $g$. If $g$ is a convex combination of cyclic shifts of another integer gap vector $h$, then

$$
\boxed{M(h)-M(g)\ \ge\ L^3\big(W(h)-W(g)\big)\ \ge\ 0.}
$$

Both differences vanish precisely for rotations. The coefficient of $L^3$ is optimal even for each fixed strict pair as the capacity contrast varies. The inequality scales to arbitrary positive capacity pairs. An explicit stability estimate also controls the sum of squared gaps.

* With a minimum gap $a\ge1$, both quantities are maximized uniquely up to rotation by taking every gap except one equal to $a$. For $a=1$ this puts the high seasons together.
* At every density the reciprocal variance is minimized uniquely up to rotation by the gaps $\lfloor(i+1)n/m\rfloor-\lfloor in/m\rfloor$.
* This balanced schedule also minimizes the arithmetic mean uniquely up to rotation for **all contrasts if $m$ divides $n$**, and for an explicit weak-contrast regime at every density.

The [technical notes](writeup/main.md) give the precise domain, the defect estimates and the relation to [the periodic model](https://web.mst.edu/bohner/papers/tbhewpgr.pdf#page=2) and [binary word majorization](https://arxiv.org/pdf/1501.00871v2). Section 1 formulates the proposed comparison. The order here uses rotations. A reversal can change the arithmetic mean even when all gaps and the reciprocal variance agree.

## Formal map

The [audit source](lean/Audit.lean) displays the definitions and principal statements in `Season` and checks all 145 named proofs.

| Lean modules | Content |
| --- | --- |
| [Timings](lean/Timings.lean), [Balance](lean/Balance.lean) | Gap coordinates, balanced windows, reconstruction up to rotation |
| [Pulse](lean/Pulse.lean), [Dynamics](lean/Dynamics.lean) | Positive orbit, conjugacy, attraction and units |
| [Discount](lean/Discount.lean), [Even](lean/Even.lean), [Mix](lean/Mix.lean) | Quantitative integer convexity and pulse comparison |
| [Potential](lean/Potential.lean), [Census](lean/Census.lean), [Comparison](lean/Comparison.lean) | `mean_comparison` and `mean_stability` via a family of telescoping observables |
| [Rigidity](lean/Rigidity.lean), [Spacing](lean/Spacing.lean) | `mean_rigid`, `reciprocal_minimum`, `spike_comparison`, `constant_comparison` |
| [Expansion](lean/Expansion.lean), [Main](lean/Main.lean) | `comparison_sharp`, `mean_minimum`, `weak_regime` and strict examples |

## Verification

From the repository root with Lean 4.37.1 and `MATHLIB_DIR` pointing to the pinned Mathlib checkout, run

```bash
python -B tools/verify_study.py studies/seasonal-population-arrangements
python -B tools/validate_repo.py --strict-clean
python -B studies/seasonal-population-arrangements/scripts/check.py
```

The independent [Python tests](scripts/check.py) evaluate 4,088 exact periodic cycles plus a reversal example. They supply no proof inputs. See [kernel replay](verification/verification.txt), [audit](verification/audit.txt), [Nanoda](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).

For independent replay, use `--keep-build` on the verifier and make `leanexport` and `nanoda_bin` available on `PATH`. With pinned Mathlib on `LEAN_PATH` run `python -B studies/seasonal-population-arrangements/scripts/replay.py`. Keep the temporary build outside the checkout before strict validation.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Literature coverage through 2026-12-27 is limited. No priority, peer review or empirical conclusion is claimed. See [scope and references](writeup/main.md) and the [repository audit guidelines](../../AI-CONTRIBUTING.md).
