# When Min-Cost fails for classifier queues

**Disproved.** Min-Cost can lose even to a fixed deterministic sequence with only three processing-time classes and five jobs. This answers the conjecture in [Dugois, Fagnon and Lucarelli, §4.3, page 9](https://arxiv.org/pdf/2610.01343v1#page=9). Their two-class theorem remains intact.

Processing times are $1,3,6$. Rows of the confusion matrix count the true classes among jobs assigned a common classifier label.

| Queue | Time 1 | Time 3 | Time 6 | Mean |
| --- | ---: | ---: | ---: | ---: |
| A | 1 | 0 | 0 | 1 |
| B | 0 | 2 | 0 | 3 |
| C | 1 | 0 | 1 | 7/2 |

Pulling a queue executes its first remaining job. Its duration becomes known on completion. All policies, **including the offline comparator**, must preserve the actual order in each queue. Only C has two possible orders of durations.

| Sequence | Total completion time if C gives 1,6 | Total if C gives 6,1 | Worst regret |
| --- | ---: | ---: | ---: |
| Offline optimum in each scenario | 30 | 39 | 0 |
| Min-Cost ABBCC | 34 | 39 | 4 |
| Fixed alternative ABCBC | 32 | 42 | 3 |

The [direct certificate](lean/Main.lean) recovers the two scenarios from the matrix. It checks both plans against every interleaving that preserves each queue. On this same instance the four exact minimax regrets are

| Scheduler | Fixed before execution | May use feedback |
| --- | ---: | ---: |
| Deterministic | 3 | 2 |
| Randomized | 12/5 | 4/3 |

## Beyond the counterexample

* **One hidden pair and arbitrary known jobs.** When the known durations lie between the two possible durations of the first unknown job, sorting one list of charges and finding a crossing solves both deterministic and randomized regret. Two different charge lists distinguish fixed from adaptive policies. The optimal lottery needs at most two plans.
* **Strict separation.** For times $1,2,3+\varepsilon$ with the same matrix and $0<\varepsilon\le1/2$, the row means remain strictly ordered. Min-Cost incurs 2, the best deterministic fixed sequence incurs $1+\varepsilon$, and the best deterministic adaptive rule incurs $2\varepsilon$.
* **One known job and an arbitrary hidden chain.** The deterministic adaptive value is a subset-sum optimum. At a common queue mean it reaches half the static value exactly when the short-job savings can be split equally.
* **Arbitrary reflected queues.** If each row is symmetric about its own mean, Min-Cost is within a sharp factor of two of every fixed randomized schedule in worst expected regret.

## Proof map

The [technical notes](writeup/main.md) describe the models, proofs and their limits. All declarations use namespace `Queue`.

| Module | Main results |
| --- | --- |
| [Frontier](lean/Frontier.lean) | `has_pivot`, `deterministic`, `randomized` for two opposing costs |
| [PairCost](lean/PairCost.lean) | `offline_inc`, `offline_dec` give the correct chain-constrained comparators |
| [Reductions](lean/Reductions.lean) | `static_model`, `adaptive_model` reduce scheduling to cuts |
| [Comparison](lean/Comparison.lean) | `static_exact`, `adaptive_exact`, `midpoint_gap` solve both games |
| [Stopping](lean/Stopping.lean) | `feedback_iff`, `static_insert`, `half_iff` solve insertion on a hidden chain |
| [Mirror](lean/Mirror.lean) | `reflected_two` retains the loss at the vector of row means |
| [Main](lean/Main.lean) | `matrix_certified`, `direct_regret`, `counterexample`, `four_values`, `strict_family` |
| [Audit](lean/Audit.lean) | Definitions, types and dependencies |

The conjecture concerns regret against a queue-constrained offline optimum. The separate Min-Max result for absolute cost is unaffected. The randomized results compare expected cost to the offline optimum in each fixed scenario, with the adversary unaware of the random draw. The literature search found no earlier resolution of the stated conjecture. Priority is unverified. These technical notes accompany the Lean code and have not been peer reviewed.

## Reproduction

From the repository root, with the pinned Lean and Mathlib available, run

```sh
python -B studies/classifier-queue-regret/scripts/check.py
python -B tools/verify_study.py studies/classifier-queue-regret
python -B tools/validate_repo.py --strict-clean
```
