# Frankl's conjecture at cube density 5/48

**Proved in Lean for this density range.** Let a finite union-closed family have $m$ distinct members on $n$ points, with at least one nonempty member. If $48m\ge5\cdot 2^n$, some point belongs to at least half of the members.

The formal contrapositive is stronger. If every point occurs in strictly fewer than half the rows, then

$$
 48m+16n\le5\cdot 2^n+54.
$$

The density threshold is about 10.42%. Below it, the additional linear term still excludes some sizes. The general conjecture remains unresolved.

## How the bound works

Take any nonempty block of points and look at the original rows lying entirely in that block. For some point of the block, the rows containing that point cover less than one third of the reduced cube after deleting the point and taking all supersets. This applies again to every smaller block, even though the internal rows need not have low frequencies.

The resulting deletion order splits the family into layers. Each row of a layer distributes a unit of mass equally among the supersets in which it is the largest row. The resulting weights increase with inclusion. Edge counting on their level sets and within the groups of supersets gives three linear estimates for each layer. We combine them by induction and omit the first column when summing the remaining deficits.

[Long, Theorem 1](https://hexagonmath.org/pdf/2612.01185v1#page=1) proves the conclusion at density $17/48$. Our question concerns $5/48$. [The proof guide](writeup/main.md) explains the constants and includes the argument behind the single-root step. The earlier [single-root study](https://github.com/richcfno1/formal-math-studies/pull/145) can be reviewed separately. The present study includes its dependencies locally.

## Lean guide

All named statements are in `Trigger`.

| Files | Main statements and purpose |
| --- | --- |
| `Model`, `RootDefs`, `Cells`, `Fibre`, `Transport`, `Reindex` | Closure families, tests and distribution over generators |
| `SmoothBase`, `Smooth`, `Layer`, `Bound`, `Stable`, `Weights` | Positive differences, stability and `single_root_iff` |
| `Cube`, `EdgeIso`, `Profile` | Definitions, `cube_edge`, `third_profile` and `root_profile` |
| `Force`, `Main` | `force_tests` and `thin_of_scarce` yield the one-third bound on every nonempty block |
| `Basin`, `UpMass` | `basin_mono` compares fibres and `small_up_mass` bounds the weighted sum |
| `DownEdges`, `Transfer` | `down_edges`, `cost_transfer` and `generator_bounds` give three estimates for the mean size of a row |
| `Split`, `Tail` | `total_scarce`, `block_size` and the induction from `tail_four` to `tail_two` |
| `Main` | `at_least_seven`, `scarce_density`, `frankl_density` and the two-row check `pair_check` |
| `Audit` | Definition bodies, signatures and axiom audit |

The ground set is a finite linearly ordered type. Any finite set can be ordered for this purpose. One may take the union of the family as the ground set. The theorem allows unused points, equal columns and either convention about including the empty set. Half-frequency includes equality. The proof uses binary union closure and has no minimality or separation assumption.

## Reproduction

Run from the repository root with the pinned Lean and Mathlib versions.

```sh
python -B tools/verify_study.py studies/union-closed-cube-density
python -B tools/validate_repo.py --strict-clean
```

The verifier checks strict compilation, all 114 theorem declarations and kernel replay. A separate local Nanoda check covered 11,474 declarations including dependencies. No enumeration or external mathematical assumption is required for the bound.

This is an AI-assisted formal study without peer review. The [literature search](metadata.json) through 2026-12-20 had restricted access to some indexes. Priority is unverified.
