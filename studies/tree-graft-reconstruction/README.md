# Extremal simultaneous grafts on a metric tree

A reference tree is known. Each new leaf has several upper bounds on its distance to specified sites. The sites may differ from leaf to leaf, and the stem lengths are unknown. What can we say about the distances between the new leaves?

**A failed separation test always has a witness involving at most five measurements. Five are sometimes necessary.** If the coupled measurements instead impose upper bounds, a witness can require an arbitrarily long chain. Both models admit exact formulas for the smallest weighted relaxation. For placements directly on the backbone, a single separation demand can also be added to the full upper network.

Read the [proof guide](writeup/main.md) for the full statements, conventions and examples.

## How the construction works

Write a graft as a point $z$ of the tree and a stem of length $h\ge0$. Its distance to site $a$ is $d(z,a)+h$. Given caps $c_i$ at sites $a_i$, choose a pair $i,j$ minimizing

$$
H=\tfrac12\min_{i,j}(c_i+c_j-d(a_i,a_j)).
$$

Include repeated indices. Place $p$ on the path between the two selected sites, at distance $c_i-H$ from $a_i$. The entire feasible region is

$$
d(p,z)+h\le H,\qquad h\ge0.
$$

A negative $H$ means infeasibility. Otherwise $(p,H)$ simultaneously maximizes every site distance. In the independent-stem model, choosing this graft for each leaf maximizes every pair distance as well. Even an alternative tree extension in which new stems share segments cannot exceed these pair bounds.

## Three consequences

| Measurements between leaves | Decision and reconstruction | Principal Lean results |
|---|---|---|
| Lower bounds | The greatest grafts test every demand at once. A fixed subsystem of at most five entries preserves the entire weighted feasibility threshold. | [`five_cells`](lean/Separation.lean), [`exact_subsystem`](lean/Prices.lean), [`five_sharp`](lean/Five.lean) |
| Upper budgets | Propagate the site caps along shortest paths. The centers of the resulting regions give a feasible placement with zero stems. | [`upper_closure`](lean/Proximity.lean), [`upper_minimax`](lean/RoutePrice.lean), [`any_cut`](lean/Chain.lean) |
| Upper budgets and one lower bound, all stems zero | Project the network onto the two relevant coordinates. A test over spanning tips gives the exact answer. | [`extend_positions`](lean/Prescribe.lean), [`mixed_tips`](lean/Main.lean) |

For the five-entry example, take two leaves, each with distance at most one to both $-1$ and $1$ on the real line. Both grafts must be at zero with zero stems. A separation of one is impossible. Removing any one of the four caps allows a leaf to move to the other site, and removing the separation also restores feasibility. If each upper bound increases and the separation decreases by the same amount, the exact threshold is $1/3$.

## Scope and provenance

The reference space is a geodesic metric tree. Repeated sites, coincident grafts and zero stems are allowed. Upper pair budgets are symmetric and nonnegative. The weighted formulas use strictly positive rates for site caps. There is no general mixed solver here for arbitrarily many lower and upper bounds together.

Distance-based phylogenetic placement, including [APPLES](https://doi.org/10.1093/sysbio/syz063), motivates the model. [Metric extension](https://arxiv.org/pdf/math/0702125#page=8) and [tropical projection](https://arxiv.org/pdf/1510.08797#page=20) provide relevant background. The [comparison notes](writeup/main.md#9-literature-and-reproducibility) also distinguish the concurrent study of scale spectra in finite tight spans. Priority is unverified. This work was produced by ChatGPT and has not had external peer review. The repository's Apache-2.0 license applies.

The [exact experiments](scripts/check.py) compare formulas with direct enumeration on subdivided trees in 240 separation and 270 upper-budget instances. They also check 984 projections onto ordered pairs of coordinates.

## Reproduction

Use Python 3.10 or newer and Lean 4.37.1 with `MATHLIB_DIR` set to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python -B studies/tree-graft-reconstruction/scripts/check.py
python -B tools/verify_study.py studies/tree-graft-reconstruction
python -B tools/validate_repo.py --strict-clean
```

The [verification log](verification/verification.txt) covers compilation with warnings as errors and `leanchecker` replay of all 13 proof modules. The [audit](lean/Audit.lean) prints 79 definitions, checks 25 principal statements and inspects all 120 theorem dependencies. See the [audit output](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The optional [Nanoda check](scripts/replay.py) exported every audited theorem and its dependencies. The [report](verification/nanoda.json) covers 10,734 declarations. To repeat it, put `leanexport` and `nanoda_bin` on `PATH`. From the repository root in a disposable checkout run

```sh
study="$PWD/studies/tree-graft-reconstruction"
python -B tools/verify_study.py "$study" --keep-build
(cd "$MATHLIB_DIR" && lake env python -B "$study/scripts/replay.py")
```

Move the retained `$study/.build` outside the checkout before strict validation.
