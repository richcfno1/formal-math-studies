# Record laws of finite martingales under drawdown constraints

**Proved in Lean.** Observe only the sequence of running maxima of a finite martingale. Can a given distribution on those paths arise from such an observation? Which distribution maximizes the expected final record?

For a fixed horizon, start with a positive record $m\le B$ and wealth $h(m)\le x\le m$. At every node the current record $M$ and wealth $X$ satisfy $M\le B$ and $X\ge h(M)$, where $h(u)<u$ for every $0<u\le B$. Branching is finite, with no prescribed degree.

* Every attainable record law is a finite mixture of **ladders**. A ladder follows a deterministic schedule of weakly increasing targets. At each step it either hits the next target or drops to the current floor and stays.
* Above the initial floor the mixture is unique. A signed inverse recovers the weights. A finitely supported probability law on valid record paths is attainable exactly when those weights are nonnegative. At the initial floor there is one possible record law.
* With proportional floor $h(u)=au$, $0<a<1$, put $r=(B/m)^{1/n}$ and $q=(1-a)r/(r-a)$ for horizon $n\ge1$. The greatest expected final record is

$$
\frac{x-(x-am)q^n}{a}.
$$

The unique maximizing record law comes from the schedule $mr,mr^2,\ldots,mr^n$. An explicit gap controls the recovered schedule's deviations. When $x>am$ and $B>m$, the same schedule realizes the largest amplification of bounded test functions under the inverse.

The [technical note](writeup/main.md) includes two couplings with identical one-time marginals and different feasibility, a derivation of the inverse, and the precise stability and conditioning bounds.

| Claim | Lean statements in `RecordLaw` |
| --- | --- |
| Martingale tree semantics and implementation | [Trees](lean/Trees.lean) · `Attain`, `ladder_tree`, [Mix](lean/Mix.lean) · `implement` |
| Reduction and unique mixtures | [Reduction](lean/Reduction.lean) · `hull_iff`, [Simplex](lean/Simplex.lean) · `unique_mixture` |
| Exact tests and exposed points | [Criterion](lean/Criterion.lean) · `intrinsic_test`, `signed_decode`, [Recovery](lean/Recovery.lean) · `exposed` |
| Optimum for any cap and boundary states | [Main](lean/Main.lean) · `arbitrary_cap`, `at_floor` |
| Stability and sharp amplification | [Optimality](lean/Optimality.lean) · `stability`, [Condition](lean/Condition.lean) · `complete_min`, `control`, `control_sharp` |

[Hill and Kertz, Proposition 2.6 and Theorem 3.6](https://doi.org/10.1090/S0002-9947-1983-0697070-7) motivate this question through their results on bounded martingale maxima. The full record path, the signed decoder and the joint optimization with a moving floor are the focus here. See [metadata](metadata.json) for related work and search limitations. Priority is unverified. This study has no independent human review.

The [regression script](scripts/check.py) checks 11,028 grid schedules in 48 settings, 160 independently generated martingale trees, and the two couplings, all with exact rational arithmetic.

## Reproduction

Use Lean 4.37.1 and the Mathlib revision pinned by the repository. From its root run

```sh
python -B tools/verify_study.py studies/drawdown-frontier
python -B tools/validate_repo.py --strict-clean
python -B studies/drawdown-frontier/scripts/check.py
```

The [build log](verification/verification.txt) records 17 proof modules and 79 audited results. See the [definition and theorem audit](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The last command is an independent numerical check outside the proof.

The [Nanoda report](verification/nanoda.json) covers all 79 theorem targets and their dependencies, totaling 18,307 declarations. For optional independent replay, put `leanexport` and `nanoda_bin` on PATH. In a disposable checkout run the verifier with `--keep-build`, then from the pinned Mathlib checkout run `lake env python -B /absolute/path/to/studies/drawdown-frontier/scripts/replay.py`. The retained local build must be outside the study for strict validation.
