# When do two sample-size moments suffice for minimax binomial estimation?

An analyst observes a positive sample size $N$ and a binomial success count $K$. The size law is independent of the unknown success probability. Suppose the analyst knows the possible sizes and the first two moments of $N$. **Could disclosing the full law improve worst-case squared error?**

**Proved in Lean.** Take any finite size menu containing $1,2,3$. Assume the moments match a law with strictly positive masses $p_1,p_2,p_3$ on those three sizes. The worst minimax risk over disclosed laws is exactly that of this three-point law. When one rule has to work across the whole ambiguity set, the answer depends sharply on the largest allowed size.

| Largest size | Cost of withholding the law |
|---|---|
| At most 5 | Zero |
| 6 | Zero exactly when $a\le1+\tau$ |
| At least 7 | Strictly positive |

Here $a$ is the unique positive root of $\sum_{i=1}^3 p_i(a^2-i)/(i+a)^2=0$. The universal algebraic constant $\tau$ lies between $0.1598$ and $0.1599$. Its exact polynomial and both kinds of size-six example are in the [technical notes](writeup/main.md). The result covers every real-valued decision rule on the observed size and count. It establishes a strict gap when disclosure helps, without giving a formula for its magnitude.

The proof also gives a finite extension criterion for general signed constraints on the size law and characterizes **all** rules that meet the anchor-law lower bound. The risk scale in Lean uses the signed parameter $2\Pr(\text{success})-1$. Divide risks by four for the original probability.

[Kun He, JASA 85 (1990), Section 2](https://doi.org/10.1080/01621459.1990.10474946) describes the squared-error ancillarity paradox. The moment-constrained comparison and threshold question are posed here. This study is separate from the classical fixed-size minimax calculation.

## Proof map

| Files | Key declarations in `Ancillary` |
|---|---|
| [Sampling](lean/Sampling.lean), [Principle](lean/Principle.lean), [Score](lean/Score.lean) | `shrink_risk`, `principle`, `score_derivative`, `risk_split` |
| [Comparison](lean/Comparison.lean), [Envelope](lean/Envelope.lean) | `compare_caps`, `dual_bound`, `sqrt_iff` |
| [Anchor](lean/Anchor.lean), [Calibration](lean/Calibration.lean) | `anchor_comparison`, `calibration`, `calibration_unique` |
| [Ambiguity](lean/Ambiguity.lean), [Robust](lean/Robust.lean) | `budget_iff`, `controls_iff`, `finite_test` |
| [Attainment](lean/Attainment.lean), [Oracle](lean/Oracle.lean) | `optimum_exists`, `strict_gap`, `disclosed_upper`, `positive_menu` |
| [TwoMoments](lean/TwoMoments.lean), [Discriminant](lean/Discriminant.lean) | `moments_iff`, `moments_disclosed`, `discriminant_iff` |
| [Cutoff](lean/Cutoff.lean), [Phase](lean/Phase.lean) | `size_large`, `unique_cutoff`, `cutoff_bounds`, `passes_classified` |
| [Main](lean/Main.lean) | `dichotomy`, `test_tuning`, `forced_improvement`, `six_success`, `six_gap` |
| [Audit](lean/Audit.lean) | Definitions, statements and all declaration dependencies |

## Checks

Run from the repository root with its pinned Lean and Mathlib.

```bash
python -B studies/ancillary-moment-minimax/scripts/crosscheck.py
python -B tools/verify_study.py studies/ancillary-moment-minimax
python -B tools/validate_repo.py --strict-clean
```

The [finite checks](scripts/crosscheck.py) supply no inputs to the proof. See the [verification log](verification/verification.txt), [audit](verification/audit.txt), [Nanoda evidence](verification/nanoda.json) and [hashes](verification/SHA256SUMS.txt).

ChatGPT developed this study under Apache-2.0. Literature searches through 2026-12-27 found related results on ancillary sample sizes. Global priority is unverified. These are technical notes with machine-checked mathematics, without peer review.
