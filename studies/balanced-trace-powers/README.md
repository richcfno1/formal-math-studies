# Repeated intersections on balanced columns with small overlaps

**Verdict.** Lean proves the finite trace bound below. It gives a necessary condition for balanced columns in an intersection-closed family. Frankl's conjecture remains open in this study.

Take a finite nonempty intersection-closed family $F$ with $m$ rows. Mark any $n$ columns, each present in exactly half of the rows. Suppose each pair of distinct marked columns occurs together in at most a quarter of the rows. Write $M$ for the number of distinct restrictions of rows to the marked columns. For **every** positive integer $r$,

$$
(2^r+n)^r \le M(2^r)^r.
$$

In particular, if $n\ge 4^r$ then $M>2^{r^2}$. If $m\le2^{r^2}$ and $n\ge4^r$, at least one pair has overlap **strictly greater** than $m/4$. There is no balance assumption on unmarked columns. A column means one ground-set element. The rows themselves need not be uniform in size.

The general counting lemma also allows a uniformly sampled finite list with repeated rows. It suffices that all intersections of $r$ entries belong to a specified output family. Traces are counted without multiplicity, while frequencies are counted with multiplicity.

## Source and scope

The single-sample estimate is a formal application of the unbiased min-entropy bound in [Gavinsky and Pudlák, Theorem 3.2, preprint p. 5](https://arxiv.org/pdf/1503.08154#page=5). We need just the event that a specified list of coordinates are all one, which permits nonpositive pair correlations. The [technical note](writeup/main.md) gives the derivation for repeated intersections. The source does not state this trace formulation. This is an AI-assisted formal contribution submitted for review, with no priority claim. The literature search was limited by database availability.

## Lean map

All statements are in namespace `TracePower`.

| Module | Statements | Role |
| --- | --- | --- |
| [Moment](lean/Moment.lean) | `score_second`, `moment` | Integer second moment and all-ones atom bound |
| [Draw](lean/Draw.lean) | `draw_closed`, `draw_count`, `draw_size` | Intersections of ordered samples with replacement |
| [Jensen](lean/Jensen.lean) | `power_mean` | Convexity estimate with denominators cleared |
| [Count](lean/Count.lean) | `fibre`, `price`, `power_bound`, `trace_bound` | Weighted counting of all possible outputs |
| [Main](lean/Main.lean) | `uniform_bound`, `uniform_gap`, `high_pair`, `parity_example` | Original family and marked columns, strict threshold and a small check |

## Reproduction

Use the repository's pinned Lean and Mathlib. Run from the repository root.

```sh
python -B tools/verify_study.py studies/balanced-trace-powers
python -B tools/validate_repo.py --strict-clean
```

[Audit.lean](lean/Audit.lean) prints the definitions, checks the main statements and lists the axioms of all proof declarations. No external data files are needed.
