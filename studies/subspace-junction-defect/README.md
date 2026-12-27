# Sharp edit distances for the rank profiles of three subspaces

**Resolved for finite-dimensional vector spaces over arbitrary fields.** Fix two subspaces $B,C$. Record the dimension of a third subspace $A$ and the dimensions of its intersections with $B,C,B+C,B\cap C$. How much of $A$ can be retained when all five measurements change?

The answer depends only on the measurements. Any prescribed source admits an optimal target, and every sequence of requested profiles lifts with all consecutive distances optimal. Requiring one representative per profile to work for **every pair simultaneously** changes the answer. Such a selection exists exactly when one anchor contains the other, or each anchor has codimension one over their intersection.

The study also determines the smallest local tests for a common intersection of dimension at least $t$. Let $N$ be the ambient dimension and $a$ the number of positive entries among the dimensions of $B\cap C$, $V/(B+C)$, $B/(B\cap C)$ and $C/(B\cap C)$. For $1\le t\le N$ the exact Helly number is $\min(a,N-t+1)$. Witnesses attain the bound in every frame, even with zero distributivity defect.

Two inverse problems use the same lifting method. One gives every attainable **rank and defect pair** under separate removal and insertion limits. The second gives the exact budget for restoring the distributive identities when all three subspaces may change and each may have its dimension locked.

[Technical exposition and proofs](writeup/main.md) · [Lean entry point](lean/Main.lean) · [Audit](lean/Audit.lean) · [Verification](verification/verification.txt)

## Origin and scope

Ian Seong, [Some Orbits of a Two-Vertex Stabilizer in a Grassmann Graph](https://doi.org/10.37236/13188), Electronic Journal of Combinatorics 32(4), P4.52 (2025), [preprint, abstract and Section 1](https://arxiv.org/pdf/2407.06239v1), studies the finite-field local graph at one of two fixed vertices. This study poses the all-ranks metric, selection, intersection and editing questions. No conjecture about these questions is attributed to Seong. Classical antecedents and the distinction from orbit classification appear in the [source comparison](writeup/main.md#prior-work).

The hypotheses allow coincident, nested, zero and full anchors. Families can be infinite and have repeated profiles. At most one prescribed representative is fixed in the intersection theorem. The distance is the sum of the two codimensions over the common intersection, so one exchange at fixed rank costs two. All capacities and comparisons are integral. The three-arm result prescribes arbitrary reductions in defect. The joint rank and defect test for one arm covers increases too.

Novelty is **unverified**. A search through 2026-12-26 found no matching resolution of the combined questions. The search had indexing and access limits. This is an AI-assisted formal study without peer review.

## Lean map

All declarations below are in `Junction`. The audit checks all 127 named proofs across 15 proof modules.

| Modules | Selected declarations | Content |
| --- | --- | --- |
| [Profiles](lean/Profiles.lean), [LineMoves](lean/LineMoves.lean) | `profile_mono`, `split_diag`, `grow_diag` | Incidence inequalities and six line extensions |
| [Lifting](lean/Lifting.lean) | `extend`, `restrict_to`, `realized_iff`, `dual_profile` | Lifting from any representative in either direction |
| [Common](lean/Common.lean), [Metric](lean/Metric.lean) | `optimal_meet`, `budget_iff`, `rho_formula`, `nearest`, `geodesic_path` | Sharp overlap, directed costs and path lifting |
| [Flags](lean/Flags.lean), [Section](lean/Section.lean) | `flags`, `assembly`, `obstruction`, `global_section` | Exact criterion for simultaneous optimal representatives |
| [Families](lean/Families.lean) | `intersection_test`, `span_test`, `helly_four` | Four-index inequalities and realizations with one member fixed |
| [Helly](lean/Helly.lean), [Sharp](lean/Sharp.lean), [HellyBridge](lean/HellyBridge.lean) | `small_obstruction`, `sharp_helly`, `sharp_threshold`, `threshold_witness` | Optimal threshold number and matching geometric examples |
| [Defect](lean/Defect.lean), [RankTarget](lean/RankTarget.lean) | `defect_range`, `adjust_rank`, `rank_and_defect` | Complete attainable set under two budgets |
| [Repair](lean/Repair.lean) | `repair`, `exact_repair` | Three independent limits and optional rank locks |
| [Main](lean/Main.lean) | `frame_exists`, `three_space`, `four_space`, `asymmetric_example` | Nonvacuity and separating examples |

## Reproduction

Run from the repository root with the pinned Lean 4.37.1 and Mathlib checkout in `MATHLIB_DIR`. The metadata records the exact revision.

```sh
python -B studies/subspace-junction-defect/scripts/check.py
python -B tools/verify_study.py studies/subspace-junction-defect
python -B tools/validate_repo.py --strict-clean
```

[check.py](scripts/check.py) computes binary subspace intersections using sets of vectors. It covers 73 frames, 56,759 source and target-profile pairs, 104,620 source and budget pairs, and 128,408 family and threshold pairs. The script also tests isometric selection by backtracking on all 70 frames through dimension four and varies three arm limits independently in 512 cases for a two-dimensional diagonal in binary four-space. These tests use no proof certificates.

For optional independent kernel replay, have `leanexport` and `nanoda_bin` on `PATH`. In a POSIX shell the following commands reuse the verifier's temporary compilation products. Use an absolute path for `MATHLIB_DIR`.

```sh
study="$PWD/studies/subspace-junction-defect"
python -B tools/verify_study.py "$study" --keep-build
libpath=$(cd "$MATHLIB_DIR" && lake env python -B -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
LEAN_PATH="$study/.build:$libpath" python -B "$study/scripts/independent.py"
```

Keep the resulting `.build` directory outside any commit and remove that local build before strict validation. The [Nanoda record](verification/nanoda.json) gives the actual targets, tool hashes, export hash and dependency count. The proofs depend only on the audited Lean declarations and the permitted foundational axioms.
