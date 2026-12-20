# A mixed compression bound for intersection products and its tensor gap

**Verdict — partial progress on Frankl's random-family inequality.** The formalization proves a support bound for arbitrary families. It also gives an exact obstruction to using that bound in place of the cross term in [Mira's equation (2)](https://github.com/Mira-Cult/math/blob/ea28013bc7ee4da8fdaa9318aefcbfe46fc46450/notes/combinatorics/union-closed-families/manuscripts/random-families.md#L24-L30). Frankl's conjecture remains open.

Take a tuple of families on one finite ground set. The intersection product consists of every distinct result of picking one row from each family and intersecting the chosen rows. At one coordinate, designate at least one family to shift down. The others may add all one-point deletions. Repeat with any list of coordinates. The number of rows common to the resulting families is a lower bound on the original product size.

The loss can grow exponentially. For each positive integer $r$ the study gives two intersection-closed families on $3r$ points with the following properties.

| Quantity | Exact value |
|---|---|
| Rows in either family | $3^r$ |
| Mean frequency of each point in their equal mixture | $2/3$ |
| Distinct cross intersections | $7^r$ |
| Best common-row count over all valid schedules | $6^r$ |

With the diagonal counts kept exact, the original example satisfies the random-family inequality strictly. Replacing the cross count by even the best scheduled common-row count puts the resulting score strictly below the required threshold. The restriction concerns the two operations specified above. A row-dependent trimming rule is covered separately by the one-step bound and is outside this obstruction.

## Guide to the proof

The [technical writeup](writeup/main.md) gives the definitions, the two three-row families, the optimal schedule and the reduction to integer comparisons. All declarations below are in the `Orient` namespace.

| Lean modules | Main statements |
|---|---|
| Operations, Shifts, Tuples, Deletion, Compression | `covered_step`, `product_sub_compress`, `common_card` and `run_product_eq_common` give the support bound and the full-schedule identity. |
| Stability, MeetClosed, Recovery | `recover` and `unique_code` give a least original row and an injective decoding for intersection-closed inputs. |
| Capacity, Example, Shorten | `common_capacity`, `example_upper` and `example_attain` certify the optimum on three points, allowing repeated instructions. |
| Rect, Factor, Frequencies, BlockSteps, Schedules | `product_blocks`, `hits_left`, `hits_right` and `common_factor` account for disjoint blocks in arbitrary interleavings. |
| Powers, Main | `tensor_gap` constructs the families. `Gap.separates` proves the strict inequalities for the compressed and original scores, with exact diagonals. |

## Conventions and scope

Rows are finite sets without multiplicity. Distinct tuples can produce the same output and equal rows are allowed in different positions. The general bound uses a nonempty index type for comparison with common rows. Individual input families can be empty. Schedules can omit and repeat coordinates. A full schedule visits every coordinate. The numerical example uses nonempty intersection-closed families and natural logarithms.

The relationship to Frankl uses the complemented form of the cited random-family question. The Lean proofs establish the support bounds, family data and score comparisons directly. They do not formalize the external equivalence theorem or claim a counterexample to it. The literature search found related compression results. Direct access to some indexes was unavailable. See [metadata](metadata.json) for details. This is a technical study without a claim of priority or peer review.

## Reproduction

From the repository root, with the pinned Lean toolchain and Mathlib cache available, run

```sh
python -B tools/verify_study.py studies/mixed-meet-compression
python -B tools/validate_repo.py --strict-clean
```

See [Audit.lean](lean/Audit.lean), the [verification log](verification/verification.txt), the [declaration audit](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt).
