# Stability of finite price menus with weighted revenue and welfare

**Resolved for single-buyer posted pricing.** A seller randomizes over at most $n$ prices before seeing a value $v\in[1,V]$. A purchase at price $p\le v$ earns the score $(1-b)p+bv$ with $0<b<1$. A rejection earns zero. How much of $v$ can the seller guarantee in expectation for every buyer, and what must a nearly optimal menu look like?

For $n\ge1$ and $V>1$, write $g=V^{1/n}$ and $D=1-b+bg$. The optimal fraction is

$$
R_*=\frac{bD^n}{D^n-(1-b)} .
$$

In the normalized model the optimal prices are uniquely $1,g,\dots,g^{n-1}$. The first receives mass $R_*g/D$. The mass at $g^i$ for $1\le i<n$ is $(1-b)R_*(g-1)/D^{i+1}$. For instance, two prices on $[1,4]$ with equal weights on revenue and welfare give $R_*=9/14$. Post $1$ with probability $6/7$ and $2$ otherwise.

The development goes beyond the optimum.

* Prescribe any subset of the consecutive price ratios, counting $V$ as the last cut. The free ratios must all be equal at optimality.
* A loss identity separates suboptimal spacing from inefficient probabilities. An explicit global bound controls the sum of squared deviations of the ratios. A two-interval perturbation proves that quadratic order is sharp for every $n\ge2$.
* Hold the prices fixed. Every nonnegative direction of slack at the left limits satisfying one linear budget is attainable sufficiently close to the optimum. This gives **sharp upper and lower bounds** on the sale probability in each interior price interval, attained locally by different lotteries.

Read the [technical notes](writeup/main.md) for the bounds, interpretation of left limits and proofs.

## Formal scope

The Lean model uses $n$ strictly increasing cuts starting at $1$ and ending below $V$, with zero weights allowed. The notes justify the reduction from arbitrary menus with at most $n$ prices. The score mixes revenue with gross welfare. Seller cost is zero, the guarantee is multiplicative, and the adversarial parameter is one buyer value. Bilateral trade with uncertain seller cost and absolute loss of gains from trade is a separate problem.

[Shixin Wang, Proposition 2, p. 14 (2024)](https://arxiv.org/pdf/2310.17392#page=14) obtains geometric spacing for the revenue objective. We formulate the strictly mixed objective and stability questions here. The work makes no priority claim for geometric spacing or for the further results. The literature search on 2026-12-27 was inconclusive about priority. These are AI-assisted technical notes without peer review.

## Lean map

All declarations are in namespace `Menu`.

| Subject | Modules | Selected declarations |
| --- | --- | --- |
| Adversary and sale convention | [Offers](lean/Offers.lean), [Limits](lean/Limits.lean) | `Feasible`, `Guarantees`, `guarantee_iff` |
| Probability optimization | [Ledger](lean/Ledger.lean), [Equalizer](lean/Equalizer.lean), [Fixed](lean/Fixed.lean) | `ledger_identity`, `weights_side`, `fixed_optimum`, `fixed_rigidity` |
| Price spacing | [Divergence](lean/Divergence.lean), [ProductBound](lean/ProductBound.lean), [Optimum](lean/Optimum.lean), [Prescribed](lean/Prescribed.lean) | `scale_energy`, `optimum_unique`, `exact_deficit`, `stability`, `pinned_optimum`, `pinned_unique` |
| Probability stability and sharp bounds | [Profiles](lean/Profiles.lean), [Local](lean/Local.lean), [Prefix](lean/Prefix.lean) | `profile_necessary`, `profile_realization`, `prefix_range`, `upper_exact`, `lower_exact` |
| Sharp order and examples | [Perturb](lean/Perturb.lean), [Main](lean/Main.lean) | `bend_deficit`, `linear_failure`, `all_ceilings`, `more_slots`, `two_prices` |

## Verification

With the [pinned Mathlib](../../mathlib-pin.txt) and Lean 4.37.1 set up according to [VERIFICATION.md](../../VERIFICATION.md), run at repository root

```sh
python -B tools/verify_study.py studies/menu-welfare-stability
python -B tools/validate_repo.py --strict-clean
python -B studies/menu-welfare-stability/scripts/check.py
```

The third command runs optional exact arithmetic checks on 1,620 schedules and additional perturbations. They are independent of the proofs. See [Audit.lean](lean/Audit.lean), the [build and replay log](verification/verification.txt), [axiom audit](verification/audit.txt), [Nanoda record](verification/nanoda.json) and [hash manifest](verification/SHA256SUMS.txt).
