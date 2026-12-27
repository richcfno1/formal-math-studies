# Sharp regret and two-round tests for coupon collection with random offers

A collector sees a fresh random menu every round and must keep one offered coupon. A **greedy rule** chooses a type with the smallest current count among those offered. How can one tell whether *every* way of breaking ties is optimal? If tie rules differ a little in short experiments, how much can this cost over time?

Lean proves a classification, a sharp observation horizon and two sharp error bounds for arbitrary finite i.i.d. menu laws.

## What the tests certify

For stock $x$, the coverage at level $k$ is $c_k(x)=\sum_i\min(x_i,k)$. Level one counts distinct types. Reaching $dk$ at level $k$ means completing $k$ sets of all $d$ types. A path reward lies in $[0,1]$ and increases weakly with every level of coverage at every date. This includes joint deadline events.

The following conditions are equivalent.

1. From any stock and over any finite horizon, every greedy rule attains at least the expected path reward of any competing rule.
2. Start with one copy of each type outside an arbitrary missing set. On any designated first offer containing two missing types, the two choices give equal chances of gaining **two** new types in two rounds under greedy play.
3. From empty stock, all greedy rules agree on the probability of retaining $n$ distinct types in $n$ rounds, for every $n\le d$.
4. The law mixes uniform subsets by block and size. Types that occur together with positive probability form complete blocks among active types. Within a block, menus of the same size have the same probability.

For $d\ge 2$, condition 3 needs all the way up to round $d$ in the worst case. A fair choice between the full menu and that menu minus one fixed type passes every shorter test. If all proper menus of positive mass have size at most $s$, testing through round $s+1$ suffices.

## What a small discrepancy costs

Let $\varepsilon$ bound the absolute difference in condition 2 **conditional on the designated first outcome**, uniformly over experiments of positive probability. Two types are linked if they can be offered together with positive probability.

| Quantity | Best universal linear bound | Lean result |
| --- | --- | --- |
| Expected advantage over a greedy rule in $T$ rounds | $\binom{T}{2}\varepsilon$ | `sharp_regret` |
| Same comparison with just two greedy rules, empty stock and $T$ distinct types as the goal | $\binom{T}{2}\varepsilon$ | `sharp_novelty` |
| Total variation between the menu law and its image under one distinct linked swap | $3^{d-2}\varepsilon$ | `variation_eq` and `sharp_recovery` |

The first coefficient is sharp even for arbitrarily small positive test errors. The recovery coefficient is attained exactly. The contrast explains why first estimating the entire menu law can give a poor regret guarantee.

## Sources and scope

[Xu and Tang, Theorem 2, p. 1085](https://people.ece.cornell.edu/atang/pub/11/Coupon_collector.pdf#page=5) established expected-time optimality for uniform draws. The questions above were formulated for this study. The [technical notes](writeup/main.md) explain the proof, give explicit examples, and compare the results to related work. Priority is unverified.

The formalization uses exact real probabilities, finite horizons and deterministic policies that may inspect the entire history of outcomes. It makes no statistical claim about estimates obtained by sampling. The bounds concern the menu distribution, which can combine several outcomes into one menu.

## Inspect and reproduce

- [Menus](lean/Menus.lean) and [Balance](lean/Balance.lean) define the process and prove the dynamic estimate.
- [Diagnosis](lean/Diagnosis.lean) and [Symmetry](lean/Symmetry.lean) give the observable tests, structural classification and inversion bounds.
- [Shocks](lean/Shocks.lean) and [Main](lean/Main.lean) give the extremal policies, sharp constants and optimal observation horizon.
- [Audit](lean/Audit.lean) prints the definitions, checks main statements and reports the axioms of all 112 theorems. See the [audit output](verification/audit.txt), [kernel replay log](verification/verification.txt), [independent Nanoda check](verification/nanoda.json) and [hashes](verification/SHA256SUMS.txt).

With the Lean and Mathlib versions in [metadata](metadata.json), run from the repository root.

```bash
python -B studies/coupon-availability/scripts/check_small.py
python -B tools/verify_study.py studies/coupon-availability
python -B tools/validate_repo.py --strict-clean
```

The standard verifier runs Lean and leanchecker. The separate Nanoda log covers all 112 named theorems and records the source and tool hashes.

The [Python checks](scripts/check_small.py) use exact fractions and are independent of the proof. They enumerate all 210 laws on three types with menu masses in multiples of one quarter. Exactly 36 pass the symmetry condition, and 30 others first show unequal greedy success at round three.
