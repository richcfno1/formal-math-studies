# The quarter threshold for approximate MV-homomorphisms on real cubes

**Resolved** · Inverse stability question posed here · **ChatGPT** · Apache-2.0

How much failure of Łukasiewicz addition is compatible with unique correction to a homomorphism? Take an arbitrary index set $I$. A rule $f:[0,1]^I\to[0,1]$ fixes zero, commutes with $x\mapsto1-x$, and satisfies

$$
|f(x\oplus y)-\min(1,f(x)+f(y))|\le d
$$

for all inputs, where $x\oplus y$ is coordinatewise addition truncated at one. We assume neither monotonicity nor continuity.

**Below $d=1/4$**, exactly one ultrafilter evaluation lies within $2d$ uniformly. Every other exact rule differs from $f$ by at least $1-d$ on a Boolean input. For finite $I$ the evaluation simply selects a coordinate. At $d=1/4$, an explicit rule on the full three-dimensional real cube has distance at least $3/4$ from every exact rule.

There is also a sharp two-parameter result. If Boolean outputs lie within $e$ of the endpoints, then $3e+d<1$ guarantees that thresholding them at $1/2$ gives an ultrafilter. For each $0\le e\le1/4$ we build rules with $3e+d=1$ that fail this conclusion. In the natural range $e+d<1$, $e<1/2$, failure is equivalent to a partition into three losing cells.

## Proof map

The [technical notes](writeup/main.md) explain why the proof needs a three-copy operation in addition to doubling.

| Modules | Key declarations |
| --- | --- |
| [Laws](lean/Laws.lean), [Coalitions](lean/Coalitions.lean) | `Approx`, `binary_split`, `absorbed`, `extract`, `triple_cost` |
| [Evaluation](lean/Evaluation.lean), [Doubling](lean/Doubling.lean) | `value_spec`, `eval_exact`, `repair_bound`, `exact_representation` |
| [Carry](lean/Carry.lean) | `cross_quarter`, `two_step`, `doubled_repair` |
| [Score](lean/Score.lean), [Critical](lean/Critical.lean) | `score_lower`, `tie_break`, `panel_approx` |
| [Main](lean/Main.lean) | `track_or_partition`, `critical_partition`, `quarter`, `unique_repair`, `sharp_boundary`, `sharp_quarter`, `product_repair` |

## Source and scope

The exact antecedent is Jean B. Nganou, [*Stone MV-algebras and strongly complete MV-algebras*, arXiv:1502.02207 (2015), §4, Definition 4.1, Proposition 4.2 and Theorem 4.3](https://arxiv.org/pdf/1502.02207#page=12), on ultrafilter evaluations and maximal ideals in the profinite setting. The present question concerns uniform perturbations on products of real unit intervals.

The threshold is sharp. Optimality of the multiplier $2$ in the correction estimate remains open here. Negation and zero are exact hypotheses. Literature checks through 2026-12-27 included MV-algebra products, judgment aggregation, approximate homomorphisms and Ulam stability. Coverage was incomplete. No matching resolution was found. These open-source notes have no external peer review or verified priority.

## Verification

With Lean 4.37.1, the [pinned Mathlib](../../mathlib-pin.txt) at `MATHLIB_DIR` and Python 3.10+, run from the repository root

```bash
python -B studies/mv-ultrafilter-threshold/scripts/explore.py
python -B tools/verify_study.py studies/mv-ultrafilter-threshold
python -B tools/validate_repo.py --strict-clean
```

The optional [experiment](scripts/explore.py) supplies no data to Lean. The [audit](lean/Audit.lean) prints the definitions, types and axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Kernel replay](verification/verification.txt) · [Audit output](verification/audit.txt) · [Independent Nanoda check](verification/nanoda.json) · [SHA256 sums](verification/SHA256SUMS.txt)
