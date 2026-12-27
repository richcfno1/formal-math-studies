# Sharp single-tail bounds and incompatible worst cases in prophet secretary

The gambler accepts the first offer above a fixed threshold in a uniformly random order of independent offers. Knowing the distribution of the maximum still leaves freedom to divide that distribution among the offers. How badly can this division affect the selected value?

**Partial result on the decomposition question.** [Loiseau, Molina, Perchet, Perez-Salazar and Verdugo](https://arxiv.org/pdf/2608.08662v1#page=20) ask for the worst decomposition under random arrival. For any one higher reward cut, this study finds the exact worst probability of reaching it and every nondegenerate optimizer at fixed item count. If the probability that no offer reaches a cut differs between two interior cuts, no decomposition can approach both worst-case bounds simultaneously, even as the number of offers grows.

## A numerical illustration

Consider a threshold of zero with possible accepted values 1, 2 and 3. Both rows have the same distribution for the maximum. In order of values 0, 1, 2, 3 its probabilities are $1/8,1/8,1/4,1/2$.

| Independent offers in random order | Probability of selecting at least 2 | Probability of selecting 3 |
| --- | --- | --- |
| First label offers 3 or 2 with probabilities $1/2,1/4$. Second label offers 1 with probability $1/2$. | $9/16$ | $3/8$ |
| First label offers 3 with probability $1/2$. Second label offers 2 or 1 with probabilities $1/2,1/4$. | $11/16$ | $5/16$ |

Each unassigned probability is at zero. The first row attains the worst two-item probability in the first column. The second row attains the worst in the second column.

## What Lean proves

Let $q$ be the probability of no acceptance and $u$ the probability that no offer reaches the higher cut. For $0<q<u<1$, put $B=q/u$. With $n+1$ items, $n\ge1$, and $r^n=B$, $0<r<1$, the smallest possible tail probability is

$$
(1-u)\frac{1-r^{n+1}}{(n+1)(1-r)}.
$$

Only one label can offer a winning value at equality. This label offers no intermediate values, and each other label independently offers an intermediate value with probability $1-r$. Three quantitative bounds control deviations from this structure. The all-horizon infimum is the earlier kernel $R_q(u)=(1-u)(1-q/u)/\log(u/q)$. The excess of the finite minimum over it has order $1/(n+1)$.

At finitely many interior cuts with positive weights, the weighted sum of the earlier kernel bounds is approachable exactly when the corresponding maximum CDF values are all equal. [The technical notes](writeup/main.md) give a positive explicit correction for distinct CDF values. The full variance-constrained competitive ratio in the source remains open.

| Lean file | Role and main results in namespace `Tail` |
| --- | --- |
| [Masks](lean/Masks.lean) | Probability laws for independent Bernoulli indicators, `avg_join` |
| [Smoothing](lean/Smoothing.lean) | Reciprocal rank and quantitative equalization, `smooth` and `limit_bounds` |
| [Contest](lean/Contest.lean) | Finite and limiting bounds, `finite_bound` and `kernel_bound` |
| [Coupling](lean/Coupling.lean) | Weighted comparison at two cuts, `coupled` and `coupled_limit` |
| [Rigidity](lean/Rigidity.lean) | `exclusion`, `concentration` and `equalization` |
| [Main](lean/Main.lean) | `equality`, `finite_rate`, `all_horizons`, `pair_gap`, `aggregate` and `sharp_profile` |

The [definition and axiom audit](lean/Audit.lean) covers 78 theorems. See its [output](verification/audit.txt), the [replay log](verification/verification.txt) and [checksums](verification/SHA256SUMS.txt). The [independent checker](scripts/check.py) evaluates 6,021 instances by enumerating categorical outcomes and permutations with exact probabilities.

## Reproduction

Use the toolchain and Mathlib commit in [metadata](metadata.json). From the repository root run

```bash
python -B studies/secretary-tail-incompatibility/scripts/check.py
python -B tools/verify_study.py studies/secretary-tail-incompatibility
python -B tools/validate_repo.py --strict-clean
```

These are technical notes for a Lean development. Priority and the correspondence to the broader open question have no independent human review.
