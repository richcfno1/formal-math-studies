# Average rarity from uniform closure probabilities

**Proved.** Fix a closure operator on a finite set of points. For each point $j$, toss an independent fair coin for every other point to make a random subset. Apply the full closure operator. If the chance of obtaining $j$ is at most one half for every $j$, then the closed sets have average size at most half the ground size. The conclusion holds with any nonnegative weights that decrease under inclusion. On a nonempty ground set the unweighted family therefore has a point occurring in at most half the rows.

**The uniform certificate persists in larger families.** Complement the closed rows inside the original ground set. In every finite union-closed extension of this family, even with new points, some original point belongs to at least half the rows. This follows by summing the inequality over the possible sets of outside points and choosing the point after summation.

The same flag tables give a lower bound on the number of intersections between two input families. It is exact when each closed set on both sides has a least generator. A single common flag triggered by two specified points yields seven eighths of the cube.

The study also proves an exact identity for a monotone rule operator. It counts deletions that eliminate every currently missing consequence. This gives another sufficient condition with a separate proof.

## Question and scope

The average-rarity convention comes from [Hachimori and Kashiwabara, section 1, page 2](https://arxiv.org/pdf/2511.19833#page=2). We ask here whether the uniform closure probabilities above suffice. Their [Conjecture 6.1](https://arxiv.org/pdf/2511.19833#page=13) concerns one rule per head. The latter is included in the common-witness corollary, for which prior work is known. See [the proof guide](writeup/main.md) for the distinction and examples.

The main hypothesis uses all subsets of the other points, including nonclosed ones. Restricting to a single round of an implication table can invalidate the result. A linear order is used to distribute mass. The test itself is independent of this order. Zero weights and an empty ground set are allowed in the signed sums. Only the existence of a point requires a nonempty ground set. The general union-closed sets conjecture remains outside the conclusion.

## Lean guide

All declarations are in `Trigger`.

| Modules | Claims |
| --- | --- |
| `Model` | Closure operator, events, pivotal positions and flags |
| `IsoSlices`, `IsoPivot`, `Iso` | `iso` bounds the weighted inner boundary of an increasing event |
| `Law`, `Totals` | `mass_identity`, `balanced` and `total_deficit` transfer sums between closed rows and the cube |
| `Charge`, `Budget`, `Pairs` | `later`, `total_fee` and `pair_cost` account for cyclic implications and pivotal positions |
| `Distribution` | `allocation_bound` and `total_allocation` compare both ways of summing the edge contributions |
| `Main` | `quantitative`, `weighted_half`, `half_average` and `half_rare` give the signed bound and its consequences |
| `Main` | `refine_cut`, `stable_average`, `stable_rare` and `block_rare` prove the uniform certificate and aggregate arbitrary indexed slices |
| `Horn` | `horn_identity`, `horn_average` and `horn_common` treat monotone rule operators, including nonidempotent ones |
| `Single`, `Overlap` | `core_flag`, `overlap_le`, `le_overlap`, `overlap_exact` and `overlap_two` bound intersection counts and identify an equality condition |
| `Audit` | Definitions, theorem signatures and dependencies on axioms |

## Verification

Run from the repository root with the pinned Lean and Mathlib revisions.

```sh
python -B tools/verify_study.py studies/closure-trigger-bound
python -B tools/validate_repo.py --strict-clean
```

The standard verifier runs strict compilation and kernel replay. A separate local Nanoda run on all 105 theorem targets checked 11,314 declarations. The examples in the exposition are explanatory calculations. The formal proofs use no enumeration certificate.

The literature search through 2026-12-20 is recorded in [metadata.json](metadata.json). Some indexes restricted access. We found prior work on the unweighted boundary inequality and the common-witness case. Priority of the quantitative bound is unverified. This is an AI-assisted formal study without peer review.
