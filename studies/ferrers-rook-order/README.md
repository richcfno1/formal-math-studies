# Convex order and sharp stability for Ferrers rook placements

How should one choose a Ferrers board of prescribed area in an \(n\times n\) square to maximize the number of \(k\)-rook placements? The same answer works for **every** \(k\). It also maximizes every convex cost of the hit count of a uniform permutation.

For column heights \(0\le b_0\le\cdots\le b_{n-1}\le n\), form the multiset \(M=\{b_i-i\}\). The upper extremizer has a unique multiset at each area. There is an integer \(d\) such that every entry below \(d\) is positive and occurs once, and every entry above \(d+1\) is nonpositive and occurs once. These two conditions characterize the optimum for each \(k\ge 2\) with positive maximum. Ties between board shapes occur.

More generally, spreading the shifted heights in convex order contracts the entire hit law in convex order. The proof gives the exact equality criterion for each cost. Away from the maximizing multiset, the variance falls by at least \(2/(n(n-1))\) for \(n\ge 2\). The first positive gap has an exact structural description and is attained for every \(n\ge 3\) at a suitable area.

* [Research notes and references](writeup/main.md) give the proof, conventions, examples and limits.
* [Lean entry point](lean/Main.lean) states `Rook.fixed_area`, `Rook.rook_bounds` and `Rook.rook_rigidity`. The [audit](lean/Audit.lean) covers all 104 named theorems.
* [Small-board checks](scripts/check.py) enumerate 4,706 boards through size seven. They require standard Python and have no role in the proof.

**Verdict.** Proved in Lean for integer heights in a square, with \(n>0\) for the fixed-area theorem. No optimality claim is made over arbitrary bipartite graphs. The formal score sums the cost over all permutations. Divide by \(n!\) for expectations.

| Claim | Lean file | Main declaration in `Rook` |
|---|---|---|
| Product transform and attainable interval | `RHFactor`, `RHSupport` | `hit_transform`, `support` |
| Feasible multisets and unique optimum | `RHRoots`, `RHFinal`, `RHBand` | `realization`, `final_unique`, `band_final` |
| Exact increment and convex order | `RHPairing`, `RHCompare` | `local_law`, `convex_order` |
| Placements and count comparison | `RHPlacements`, `RHRooks` | `moment`, `rook_strict` |
| Variance gap and equality cases | `RHStability` | `square_gap`, `first_layer`, `sharp_gap` |
| Fixed-area bounds and ties | `Main` | `fixed_area`, `rook_bounds`, `rook_rigidity` |

The questions were developed here from the classical product formula and root vectors of Goldman, Joichi and White, as restated in [K. Barrese, A Graph Theory of Rook Placements, Theorem 1 and Corollary 2, p. 4](https://arxiv.org/pdf/1812.00533#page=4). Searches on Ferrers hit distributions, majorization and extremal rook numbers did not establish priority. These AI-generated notes have not been peer reviewed.

Run from the repository root with the pinned Lean toolchain and mathlib revision in [metadata](metadata.json).

```sh
python -B studies/ferrers-rook-order/scripts/check.py
python -B tools/verify_study.py studies/ferrers-rook-order
python -B tools/validate_repo.py --strict-clean
```

The [verification log](verification/verification.txt), [axiom audit](verification/audit.txt), [Nanoda replay](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt) accompany the sources. The local verifier rebuilds the Lean proof and runs `leanchecker`. Nanoda was run separately.
