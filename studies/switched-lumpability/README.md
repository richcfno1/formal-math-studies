# Identifying strong lumpability by switching the direction of time

**Proved.** A sensor shows one bit of a stationary finite Markov chain. An experimenter controls the mixture of forward and reverse dynamics at each step. Can the observable distributions tell whether the original forward chain has constant transition probabilities to each observed block within each starting block?

The answer depends only on the allowed consecutive settings. Whenever any collection of legal word distributions, even at unbounded length, can answer the question uniformly, **three two-step tests suffice**. Some designs require all three. If identification fails, two strictly positive five-state chains with the same uniform stationary distribution and the same sensor already witness failure. They agree on every legal word and disagree about strong lumpability.

This is a self-posed extension of the block criterion and reversible variance argument in [Kemeny and Snell, Chapter VI, Theorems 6.3.2 and 6.4.8](https://math.pku.edu.cn/teachers/yaoy/Fall2011/Kemeny-Snell_Chapter6.3-4.pdf). The [mathematical notes](writeup/main.md) give the exact conjecture and proof.

## A design rule

Write $P_s=((1+s)P+(1-s)P^*)/2$ for $|s|\le1$. Let $F(s,t)$ be the observed joint probability of ones at both endpoints of a two-step path, minus its prediction using the two observed pair laws. A design identifies strong lumpability exactly when evaluating at $(-1,1)$ on the space
$$
\{A+B(t-s)-Cst\}
$$
is a linear combination of at most three allowed evaluations. In particular **constant settings always fail**, even with every constant available and arbitrary observation lengths.

A quantitative result concerns errors in $F$. Restrict both settings to $[-p,q]$, with $0\le p\le q\le1$ and $q>0$. These are the sharp multipliers from uniform pairwise discrepancy in $F$ to discrepancy in forward within-block variance.

| Allowed ordering | Sharp multiplier |
|---|---|
| Both orders | $(2+q^2-pq)/(q(p+q))$ |
| $s\le t$ | $1+2(p+q-2pq)/(q^2(p+q))$ |
| $t\le s$ | $1+2/q^2+4/q$ |

Both bits must have positive probability and the stationary law must have full support. The theorems concern exact distributions and deterministic errors in the two-step discrepancies. Sampling error and access to reverse dynamics are outside scope.

## Lean map

All declarations use namespace `Lump`.

| Module | Representative results |
|---|---|
| [Switch](lean/Switch.lean) | `stationary`, `complement`, the protocol and word model |
| [Observable](lean/Observable.lean) | `observable`, `energy_zero` |
| [Stencil](lean/Stencil.lean) | `evaluate`, `recover`, `stable` |
| [Five](lean/Five.lean) | `small`, `model_defect`, `model_energy` |
| [Words](lean/Words.lean) | `prediction`, `all_words` |
| [Realize](lean/Realize.lean) | `realize`, `invisible`, `identification`, `obstruction`, `stability` |
| [Three](lean/Three.lean) | `compression`, `bounded_iff` |
| [Windows](lean/Windows.lean) | `full_bound`, `up_bound`, `down_bound` |
| [Extrema](lean/Extrema.lean) | `full_lower`, `up_lower`, `down_lower` |
| [Main](lean/Main.lean) | `identified`, `homogeneous_failure`, `irreducible`, `three_rates` |

## Reproduction

From the repository root, use the pinned Lean and Mathlib versions in [metadata.json](metadata.json).

```sh
python -B studies/switched-lumpability/scripts/checks.py
python -B tools/verify_study.py studies/switched-lumpability
python -B tools/validate_repo.py --strict-clean
```

The first command is an independent finite stress test using Python's standard library. The proof does not use its output. [Audit.lean](lean/Audit.lean) prints definitions, checks statements and lists dependencies. The repository verifier performs strict compilation and Lean kernel replay. The separate [Nanoda record](verification/nanoda.json) gives the 130 export targets, tool and source hashes, allowed dependencies and export checksum. Nanoda checked 13,683 declarations in that export.

This is a technical study under Apache-2.0. The literature search recorded in the metadata is incomplete. No priority or peer-review claim is made.
