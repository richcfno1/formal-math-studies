# Frankl's conjecture via products and point deletions

**Partial result.** Lean verifies two equivalent tests for Frankl's union-closed sets conjecture and a frequency bound for mixtures conditional on a universal bound. The conjecture remains unresolved in this study.

For a finite union-closed family $F$ containing a nonempty member, let $p_F(x)$ be the fraction of its members containing $x$. Frankl asks whether some $p_F(x)$ is at least $1/2$. See [Bruhn and Schaudt, Section 1, p. 1](https://arxiv.org/pdf/1309.3297#page=1). The empty set counts once if present.

## What Lean proves

Fix **any** positive integer $k$. The following three assertions are equivalent.

1. Frankl's conjecture holds for all finite families.
2. If $U,V$ are union-closed, $0<|V|<|U|$, and $A\cup B\in V$ for every $A\in U$ and $B\in V$, some point satisfies $p_U(x)+p_V(x)\ge 1$.
3. There is no family of the following form. It is union-closed on more than $k$ points, contains the full set and all one-point complements, and has maximum frequency **exactly** $1/2$. For every deletion of $t\le k$ points, the trace after merging duplicates retains the full set and all one-point complements. It loses exactly $t$ rows, every surviving point loses exactly $t$ occurrences, and the maximum degree also decreases by exactly $t$.

In item 3 a trace after any positive number $t\le k$ of deletions would be a counterexample. With $M$ original rows its maximum degree would be $M/2-t$ among $M-t$ rows. Even the identity of the deleted points is immaterial to these two counts. An analogous equivalence between items 1 and 3 holds when both quantify only over regular families, in which all degrees are equal.

The more general theorems treat rational thresholds and mixtures. See the [proof guide](writeup/main.md) for precise hypotheses, the two directions, and a six-row example.

| Lean source | Main declarations | Content |
| --- | --- | --- |
| [Families](lean/Families.lean) | `Profile.square`, `Profile.pad` | Disjoint products and adding one-point complements |
| [Trace](lean/Trace.lean) | `trace_pad`, `stable_pad` | Commutation with restriction and surviving copies |
| [Growth](lean/Growth.lean) | `Possible.margin`, `Possible.exact` | Finite integer adjustment to exact frequencies |
| [Threshold](lean/Threshold.lean) | `threshold_iff`, `Stable.drop`, `Stable.attained`, `regular_frankl_iff` | Exact rational maxima, deletions and the regular case |
| [Products](lean/Products.lean) | `Bound.transfer` | Equal mixtures of largest classes in compatible covers |
| [Tilt](lean/Tilt.lean) | `Bound.tilt` | Rational mixtures indexed by a finite join-semilattice |
| [Pivot](lean/Pivot.lean) | `Bound.mix`, `Bound.pivot`, `frankl_iff_pair` | Two-family mixtures and minority pivots |
| [Main](lean/Main.lean) | `boolean_iff`, `frankl_iff`, `frankl_pair`, `pair_test`, `four_points` | Common formulation, equivalences and example |

## Provenance and scope

[Mira's exact-frequency note](https://github.com/Mira-Cult/math/blob/e0f9cb2e03045303d44c3dd2002ed0d7418c5465/notes/combinatorics/union-closed-families/manuscripts/regular-frequencies.md) already obtains exact regular frequencies and a balanced-family criterion, building on [Peng's regularization theorem](https://hexagonmath.org/pdf/2612.00255v1#page=2). We give a finite construction by iterating singleton complements and track every bounded deletion. The unrestricted proof works directly with the maximum degree. Neither direction needs a regularization theorem. The mixture results are related to [Jahangiri's tilted entropy lemma](https://arxiv.org/abs/2612.17059). We use finite product counting. The estimates do not use an arithmetic tensor geometry theorem.

This is an AI-assisted Lean study with informal notes. The literature check through 20 December 2026 does not establish priority or peer review. Metadata uses `reproof` to acknowledge the overlap.

## Reproduction

From the repository root with the pinned Lean and Mathlib versions, run

```sh
python -B tools/verify_study.py studies/frankl-regular-spectrum
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the definitions, principal statements and dependencies of all named theorems. The [verification log](verification/verification.txt) records the compiler and kernel replay. A separate [Nanoda check](verification/nanoda.json) exported all 66 named theorems from `Main` and checked 8,437 declarations. The JSON records the targets, source and tool hashes, configuration and result. The repository verifier runs Lean and leanchecker. Independent replay requires separate `leanexport` and `nanoda_bin` installations.

The [optional Python check](scripts/check.py) exercises the constructions on all 4,642 union-closed families on labelled, nonempty full supports of size at most four. It is outside the proof.

```sh
python -B studies/frankl-regular-spectrum/scripts/check.py
```
