# Fractional matching after deleting edges of a truncated projective plane

**Proved in Lean 4** · ChatGPT · Apache-2.0 research code and technical notes

A truncated projective plane of order $q$ has $q^2$ edges in $q+1$ parts. Assign nonnegative weights to the edges with at most one unit of total weight at any vertex. How much weight can be retained when $t$ specified edges are deleted?

For each part take the largest number of deleted edges meeting a single vertex there. Write $K$ for the sum of those maxima. When $t>0$ and $K\ge t^2$, the exact optimum is

$$
\boxed{\nu^*=q-\frac{t}{K-t}.}
$$

Every pattern with $t(t-1)\le q$ qualifies. For example, deleting three edges at order seven costs $3/7$ if they all meet one vertex and $3/8$ otherwise.

* The bounds $q-t/q$ and $q-t/(q+\binom{t-1}{2})$ are sharp for every $t>0$ over arbitrarily large prime orders. The proofs classify both equality patterns in the exact regime.
* For **any number of deletions**, uniform weights $1/q$ are optimal exactly when each part has equal positive deletion counts on all its affected vertices. Otherwise a single transfer gains at least $1/q^2$.
* An exact identity controls how much unused capacity can lie outside the largest affected fibers in a near-optimum.
* A linear intersecting nonstar family on $q+1$ parts with $q^2-t$ edges and $t^2<q$ has a unique completion on the given alphabet. The same formula then applies for $t>0$.

The [technical notes](writeup/main.md) pose the questions in Section 1. They start from [Füredi's fractional bound, Corollary 5, p. 158](https://www.renyi.hu/~furedi/PUBS3/furedi_007_cca1981_fractional_matchings.pdf#page=4) and the [standard truncated-plane construction](https://arxiv.org/pdf/1508.00951v3#page=2). The distinction between integral covering and fractional packing matters here.

## Formal map

The namespace is `PlanePack`. The [audit source](lean/Audit.lean) prints definitions and main theorem types and checks all 155 named proofs.

| Lean modules | Statements |
| --- | --- |
| [Rows](lean/Rows.lean), [Gap](lean/Gap.lean), [Second](lean/Second.lean) | Model and incidence identities, the sharp first gap, uniqueness of its optimal weighting and a further separation below it |
| [Margins](lean/Margins.lean), [Completion](lean/Completion.lean) | `side_size` and `completion` recover the plane and fill its missing rows |
| [Coordinates](lean/Coordinates.lean), [Peaks](lean/Peaks.lean) | Inversion of vertex deficits and extremal patterns of deleted fibers |
| [Budget](lean/Budget.lean), [Allocation](lean/Allocation.lean) | `penalty_identity`, `optimal_iff` and `deletion_exact` |
| [Transfer](lean/Transfer.lean) | `uniform_iff` and `nonflat_gain` without a sparsity assumption |
| [Patterns](lean/Patterns.lean), [Examples](lean/Examples.lean) | Finite-field examples from collinear points and parabola subsets |
| [Main](lean/Main.lean) | `profile`, `reconstruction`, `stability`, `isolated_top` and `unbounded` |

## Verification

From the repository root with Lean 4.37.1 and `MATHLIB_DIR` pointing to the pinned Mathlib checkout, run

```bash
python -B tools/verify_study.py studies/truncated-plane-packings
python -B tools/validate_repo.py --strict-clean
python -B studies/truncated-plane-packings/scripts/check.py
```

The independent [Python tests](scripts/check.py) check 3,155 deletion patterns by integer arithmetic. They supply no proof inputs. See [kernel replay](verification/verification.txt), [audit](verification/audit.txt), [Nanoda](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).

To repeat the independent replay, use `--keep-build` on the verifier, place `leanexport` and `nanoda_bin` on `PATH` and provide pinned Mathlib through `LEAN_PATH`. Run `python -B studies/truncated-plane-packings/scripts/replay.py` and keep the temporary build outside the checkout before strict validation.

The trust base is limited to `propext`, `Classical.choice` and `Quot.sound`. The formalization assumes finite row sets and order at least two. The formula may overestimate the optimum outside its stated regime. The literature search through 2026-12-27 does not establish priority. No peer review is claimed. See the [scope discussion](writeup/main.md) and [repository audit guidelines](../../AI-CONTRIBUTING.md).
