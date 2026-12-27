# Exact composition and sharp defects for directed graph denoisers

When can we denoise in successive passes and get the exact answer to a single optimization with all penalties combined? The criterion below uses only the capacities, vertex masses and error limits. It applies to any finite number of passes. A three-vertex example shows why testing all two-pass subsystems can give the wrong answer for a fixed sequence.

Let $m_i>0$ be fixed vertex masses. A layer has nonnegative directed capacities $G_{ij}$ and returns the unique minimizer

$$
P_G(y)=\arg\min_x\left[\frac12\sum_i m_i(x_i-y_i)^2+
\sum_{i,j}G_{ij}(x_i-x_j)_+\right].
$$

For $i\ne j$ compute

$$
\delta_{ij}(H)=H_{ij}(1/m_i+1/m_j)+
\sum_{k\ne i,j}\min\left\{
\frac{H_{ik}}{m_i}-\frac{H_{jk}}{m_j},
\frac{H_{kj}}{m_j}-\frac{H_{ki}}{m_i}
\right\}.
$$

**Fixed layers.** For each layer $G$, let $H$ be the sum of all later layers. Check $\delta_{ij}(H)\ge0$ in both directions of every pair where $G_{ij}+G_{ji}>0$. All the tests pass exactly when the sequence gives $P_{\sum G}$ on every input. If each layer can be scaled arbitrarily and independently, apply the test to each earlier and later pair of layers instead.

**Uncertain layers.** Allow each arc to vary in an interval. Before each pass add an arbitrary bias within coordinate bounds. The comparison is with one joint pass on the original data plus the sum of those same biases. At each layer use its upper support, and sum all later capacity intervals and absolute bias bounds. For the ordered test $i,j$, choose the later aggregate $H$ at the upper endpoint on row $j$ and column $i$, and at the lower endpoint elsewhere. Replace zero in the test by the sum of the later bias bounds at $i$ and $j$. This remains necessary and sufficient. A failed test implies a strict objective gap for some allowed realization.

**Sharpness.** With only the input difference $y_i-y_j=a$ specified, the largest possible positive part of the fitted difference is $(a-\delta_{ij})_+$. With uncertainty we compute the worst directed contribution to the joint duality gap. Each individual bound is attained. Their sum gives a bound without a claim of simultaneous attainment.

## Proof guide

All declarations below are in `Fusion`. The [technical note](writeup/main.md) includes the extremizers, the three-vertex example and the derivation of the uncertainty test.

| Topic | Main results | Modules |
|---|---|---|
| Primal and dual problems | `dual_tight`, `KKT.growth`, `minimizing`, `converse` | Arcs, Dual, Fidelity, Prox |
| Ordered input and output differences | `sharp_margin`, `envelope`, `respects_iff` | Margin, Extremal, Envelope |
| Exact composition and the semigroup problem | `no_cancel`, `pair_iff`, `cascade`, `semigroup_iff` | Overlay, Compatible, Cascade, Dilations |
| Varying weights and a separation example | `uniform`, `Example.masked` | Uniform, Masking |
| Sharp loss under uncertainty | `Band.robust_pair`, `Noise.sharp`, `sharp_loss`, `total_bound`, `secure_iff` | Uncertain, Noise, EdgeLoss, Obstruction |
| Arbitrary pass sequences with errors | `sums`, `reduction`, `uncertain`, `failure` | Ranges, Bundles, ChainRule, Main |

## Context and checks

[Kirisits, Scherzer and Setterqvist, Section 5](https://www.csc.univie.ac.at/paper/KirSchSet19a.pdf#page=16) study the graph TV semigroup question. [Yu, Theorem 1](https://papers.nips.cc/paper/4863-on-decomposing-the-proximal-map.pdf#page=3) gives a sufficient condition for decomposing a proximal map. This study poses its own classification and quantitative questions. Priority is unverified. We make no claim for coupled uncertainty, vector features, changing vertex masses or continuous-time evolution.

Run from the repository root using the pinned Lean and mathlib environment.

```sh
python -B studies/directed-fusion-defect/scripts/check.py
python -B studies/directed-fusion-defect/scripts/stacks.py
python -B tools/verify_study.py studies/directed-fusion-defect
python -B tools/validate_repo.py --strict-clean
```

The scripts solve small instances by exact enumeration of ordered partitions. No numerical optimizer or proof oracle is used. See [Audit.lean](lean/Audit.lean), [kernel replay](verification/verification.txt) and the [independent checker record](verification/nanoda.json).
