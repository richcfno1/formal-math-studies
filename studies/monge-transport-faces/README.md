# Recovering Monge costs and optimal faces from fixed-margin quotas

**Verdict — proved in Lean 4.** The question studied here is whether a single pair of finite marginals suffices to identify a Monge transportation cost when an experimenter can impose lower quotas. The observation is the **increase** in the minimum total cost after the quota is imposed.

Consider an $(n+1)\times(m+1)$ table with strictly positive row and column totals of the same sum. Choose any $h>0$ no larger than the smallest total. At each interior cut $(i,j)$ compare the total of rows through $i$ to that of columns through $j$, using zero-based coordinates.

* If the row prefix is smaller or equal, require at least $h$ at $(i,j+1)$.
* Otherwise require at least $h$ at $(i+1,j)$.

Each experiment starts from the same unrestricted problem. The **$nm$ distinct observations** recover the cost up to adding row and column terms, even when some cumulative totals agree or differ by less than $h$. No smaller collection can identify a strictly Monge cost, even if the probes use arbitrary feasible simultaneous lower quotas. The proof includes a transcript formulation for deterministic adaptive experiments.

With a dense grid of probes, recovery uses four neighboring observations per curvature. The local error constant for this formula is sharp. If $h$ also fits below every nonzero prefix separation, the zero observations give precisely the cells used by some optimum, and they determine inclusion of optimal faces. A formal $2\times2$ example shows why this extra condition matters for reading supports directly.

## Relation to earlier results

The starting point is [González-Sanz, Groppe and Munk, Section 2.2, Corollary 2.13](https://arxiv.org/pdf/2410.23146v4#page=12) on finite inverse transport with different marginal pairs. The quota design and its query count are questions posed in this study. The forward northwest rule is classical. See also [Nickel, Puerto, Ramoser and Torrejon, Section 2](https://arxiv.org/pdf/2602.15151#page=6). See the [technical note](writeup/main.md) for proofs, a worked example and the scope of the literature search.

## Where to look in Lean

All declarations use namespace `Monge`.

| Modules | Selected results |
| --- | --- |
| [MassGrid](lean/MassGrid.lean), [Completion](lean/Completion.lean) | `north_plan`, `fill_dominates` for arbitrary nonnegative balanced data |
| [Curvature](lean/Curvature.lean), [GlobalMonge](lean/GlobalMonge.lean) | `sameCost_iff`, `monge_iff_global`, `cost_gap` |
| [QuotaValue](lean/QuotaValue.lean), [Probe](lean/Probe.lean) | `penalty_exact`, `free_quotas`, `signal_exact` |
| [DenseProbe](lean/DenseProbe.lean), [Faces](lean/Faces.lean), [TwoByTwo](lean/TwoByTwo.lean) | `recover`, `noise_sharp`, `signal_bounds`, `active_atom`, `face_order`, `large_pin_misses` |
| [Orientation](lean/Orientation.lean), [NearCut](lean/NearCut.lean), [Maximum](lean/Maximum.lean) | `entry_cases`, `near_structure`, `half_weight`, `isolate_flank` |
| [Compressed](lean/Compressed.lean), [Information](lean/Information.lean), [Main](lean/Main.lean) | `samples_injective`, `signed_solution`, `query_lower`, `target_injective`, `inverse_iff`, `consistency` |

## Reproduce

Run these commands at repository root with Lean 4.37.1, the [pinned Mathlib](../../mathlib-pin.txt) and Python 3.10 or newer.

```bash
python -B studies/monge-transport-faces/scripts/crosscheck.py
python -B tools/verify_study.py studies/monge-transport-faces
python -B tools/validate_repo.py --strict-clean
```

The [Python experiment](scripts/crosscheck.py) independently enumerates 6,000 feasible integer tables over 812 pairs of margins. The proof itself uses real masses. It does not rely on enumeration. The [audit](lean/Audit.lean) covers every declaration. The [build log](verification/verification.txt), [printed definitions and axioms](verification/audit.txt), [Nanoda record](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt) document the verification.

ChatGPT developed this open-source study under [Apache-2.0](../../LICENSE). The literature search closed on 2026-12-26. Priority remains unverified. These are technical notes without peer review.
