# Factorial ambiguity and reconstruction from ultrametric samples

A sample of leaves has a diameter, the height of the youngest vertex containing the entire sample. Knowing this diameter distribution for every sample size can still leave factorially many ranked trees indistinguishable. A small change to the observations restores identifiability.

**Verdict.** Proved for the following two finite models.

* For a binary tree on $n\ge2$ unlabeled leaves with distinct internal ranks, draw independent uniform leaves with replacement. The two- and three-draw marginal diameter laws determine all marginal diameter laws. For any prescribed multiset of child-size pairs, the largest ambiguity occurs exactly when every branch of a given size is created before that size is used as a child. Sorting by output size always attains the bound. Over all trees, some fiber has size at least $n!/16^n$ and every fiber has size at most $(n-2)!$.
* For finite ultrametric spaces of at least two points, assume that each positive distance labels a single branching ball. Arbitrary branching degrees are allowed. Pair counts and the support of $(d(X,Y),d(X,Z))$ at $0<i<j$ determine the space up to isometry. The support records which pairs of distances can occur when one sample is shared.

The counting theorem uses chronological records and crossing tuples. The reconstruction theorem starts directly from distance matrices. The [research notes](writeup/main.md) explain the standard identification between these descriptions. The Lean development treats them separately.

| Claim | Lean file | Main declaration in `TreeD` |
|---|---|---|
| Recovering all marginals | `UTData`, `UTFiber` | `crossing_count`, `sufficient` |
| Counting and validating the records | `UTFiber`, `UTRank`, `UTUpper` | `formula`, `record_injective`, `child_once`, `leaf_count` |
| Optimal ordering and exact ties | `UTBalance`, `UTOptimum` | `reorder_complete`, `full_capacity`, `maximize` |
| Factorial-scale upper and lower bounds | `UTUpper`, `UTLower`, `Main` | `upper`, `lower`, `worst_case` |
| Sparse reconstruction | `UTClade`, `UTParent`, `UTIso` | `clade_eq`, `attachment_eq`, `iff_observed`, `iff_joint` |
| Explicit collisions | `Main` | `collision_five`, `pair_insufficient` |

These questions were formulated here, motivated by [Grieshammer, Theorems 3.11 and 3.17](https://arxiv.org/pdf/1903.02782#page=16). The exact count for a specified family-size history and the five-leaf example have prior art in [Sainudiin, Stadler and Véber, Proposition 13 and Table 2 in the author manuscript](https://www.researchgate.net/publication/262307450_Finding_the_best_resolution_for_the_Kingman-Tajima_coalescent_theory_and_applications). The count is rederived here. Searches on coalescent histories and ultrametric reconstruction leave priority of the extremal and observation results unverified. These AI-generated notes have not been peer reviewed.

Run from the repository root with the pinned toolchain and mathlib revision in [metadata](metadata.json).

```sh
python -B studies/ultrametric-sample-diameters/scripts/check.py
python -B tools/verify_study.py studies/ultrametric-sample-diameters
python -B tools/validate_repo.py --strict-clean
```

The [script](scripts/check.py) checks trees through nine leaves with standard Python. The proof is independent of the enumeration. The [audit](lean/Audit.lean) includes all 96 named theorems. See the [verification log](verification/verification.txt), [axiom audit](verification/audit.txt), separate [Nanoda replay](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).
