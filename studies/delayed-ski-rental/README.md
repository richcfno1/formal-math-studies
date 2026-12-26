# Optimal randomized ski rental when purchase reports arrive late

**Resolved for the model below.** A skier privately picks a day on which to buy. The season can end after any day, and the person choosing when it ends learns of the purchase through a delayed report. The delay law can change with the purchase day. Which purchase distributions are optimal? Conversely, can the report mechanism force a particular set of purchase days?

Lean verifies a unique optimal competitive ratio, a buyer attaining it, and a distribution of at most $B$ causal stopping rules that certifies the lower bound against every buyer. It describes all optimal purchase laws. They have one independent parameter per optional day. The vertices are exactly the binary parameter choices. Every assignment of mandatory, optional and forbidden days with the last day mandatory can occur, using just two possible report times per purchase.

There is also a sharp formula for a prescribed purchase calendar. Measure consecutive gaps $d_j$ from day zero to the allowed **one-based** purchase days, including $B$. Put

$$
P=\prod_j\left(1+\frac{d_j}{B-1}\right).
$$

Every buyer restricted to that calendar faces a ratio of at least $P/(P-1)$ under every channel. A deterministic channel attains this bound and makes precisely these days mandatory. Allowing another day strictly decreases the bound.

For example, at price $B=3$ the calendar consisting of days two and three gives $P=3$ and ratio $3/2$. A uniform lag of one day also gives $3/2$, with day one optional. The [technical note](writeup/main.md) computes both endpoint strategies and explains the difference.

## Model and source

The baseline is [Grötschel, Krumke, Rambau, Winter and Zimmermann, *Combinatorial Online Optimization in Real Time*, ZIB-Report 01-16 (2001), §2.2, Definition 2.6, equation (2), and Example 2.7, p. 6](https://webdoc.sub.gwdg.de/ebook/e/2003/zib_2/reports/ZR-01-16.pdf#page=7). The delayed-report and inverse questions are posed here. The report is a restriction on the information available to the adaptive offline adversary.

* Rent costs one per day. A purchase costs the integer $B=b+1\ge2$. Lean uses zero-based days, so buying on day $i$ follows $i$ rentals.
* A plan may assign mass to arbitrarily late days or never buy. Each silent deadline is finite with no common bound. On the report day the adversary may end the season immediately.
* The criterion is $\mathbb E[\mathrm{ALG}-r\,\mathrm{OPT}]\le0$ for every causal rule. An expectation of samplewise ratios would define a different problem.
* The post-purchase channel has a finite outcome set with arbitrary real probabilities conditional on the purchase day. There are no earlier signals, false reports or changes to purchase costs.

## Proof map

All names below are in namespace `Ski`. [Audit.lean](lean/Audit.lean) prints all definitions, checks all 153 theorem statements and reports the axioms of each.

| Files | Representative results |
| --- | --- |
| [Channel](lean/Channel.lean), [Stopping](lean/Stopping.lean) | `attack_worst`, `tail_penalty`, `optimal_capped` reduce all finite stopping times and control mass at infinity. |
| [Prices](lean/Prices.lean), [Fill](lean/Fill.lean), [Threshold](lean/Threshold.lean) | `price_cover`, `fill_mass`, `critical_exists`, `critical_unique` give the two recursions and the single crossing. |
| [Rigidity](lean/Rigidity.lean), [Policies](lean/Policies.lean), [Vertices](lean/Vertices.lean) | `endpoint_mass`, `dual_unique`, `encode_fill`, `fill_encode`, `vertex_iff` describe all optimizers. |
| [Saddle](lean/Saddle.lean), [Main](lean/Main.lean) | `weighted_bound`, `game_solution`, `optimal_iff`, `finite_defeat` solve the original unbounded game. |
| [Sensitivity](lean/Sensitivity.lean), [Lag](lean/Lag.lean) | `flat_iff`, `value_stability`, `lag_strict` characterize sensitivity and strict improvement. |
| [Binary](lean/Binary.lean), [Synthesis](lean/Synthesis.lean), [Main](lean/Main.lean) | `inverse_design`, `binary_channel_realization` construct arbitrary feasible day patterns. |
| [Calendar](lean/Calendar.lean) | `calendar_lower`, `calendar_attained`, `strict_calendar` give the sharp gap formula. |
| [Dropout](lean/Dropout.lean), [Examples](lean/Examples.lean) | `geometric_policy`, `saturation`, `saturated_columns`, `dropout_strict`, `tie_three` establish the uniform revelation transition and small cases. |

## Reproduction

Use Lean 4.37.1 with a built Mathlib checkout pinned to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `MATHLIB_DIR` to that checkout. Run from the repository root.

```sh
python -B studies/delayed-ski-rental/scripts/check.py
python -B tools/verify_study.py studies/delayed-ski-rental
python -B tools/validate_repo.py --strict-clean
```

The first command is an exact-rational experiment using only the Python standard library. The proof requires no experiment output. The verifier compiles the 17 modules with warnings as errors and replays them with `leanchecker`. See the [verification log](verification/verification.txt) and [axiom audit](verification/audit.txt).

An optional independent replay uses `leanexport` and `nanoda_bin` on PATH. Set `LEAN_PATH` to the absolute search path of the built Mathlib installation and run `python -B studies/delayed-ski-rental/scripts/nanoda.py`. It builds in a temporary directory and writes a JSON report to standard output. The [recorded replay](verification/nanoda.json) gives the targets, tool hashes, configuration and result.

**Scope of novelty.** A search through 2026-12-26 found the classical endpoints and related models but no solution to the stated delayed-report and inverse questions. Coverage was incomplete. The priority of this AI-assisted study is unverified, and it has not undergone peer review. See [metadata](metadata.json) and the literature discussion in the [technical note](writeup/main.md). The repository Apache-2.0 license applies.
