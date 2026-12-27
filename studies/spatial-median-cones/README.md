# Sharp reach and contact stability of weighted geometric medians

**Resolved for finite labeled samples in real inner product spaces.** Suppose report $i$ has nonnegative weight $w_i$ and may lie anywhere in a ball of radius $R_i$ centered at zero. Some unrestricted reports have total weight $B\ge0$. Which points can occur as a geometric median of the resulting sample? A median means any global minimizer of the weighted sum of distances.

For a proposed point $D u$ with $D>0$ and $\|u\|=1$, take $S=\{i:R_i<D\}$ and $H=B+\sum_{i\notin S}w_i$. Each label in $S$ contributes two numbers

$$
a_i=w_i\sqrt{1-(R_i/D)^2},\qquad b_i=w_iR_i/D .
$$

Write $A=\sum_{i\in S}a_i$ and $L=\sum_{i\in S} b_i$. The following conditions are **necessary and sufficient**, including equality.

| Ambient space | Exact test |
| --- | --- |
| Line | $\sum_{i\in S}w_i\le H$ |
| Plane | $A^2+Q^2\le H^2$ with $Q=\min_{T\subseteq S}\left\lvert 2\sum_{i\in T}b_i-L\right\rvert$ |
| At least three dimensions | $A^2+Q^2\le H^2$ with $Q=\max(\{0\}\cup\{2b_i-L:i\in S\})$ |

In the plane, attaining the projection bound $H=A$ requires an exact partition of the transverse lengths. In higher dimension they need only form a closed polygon. Three unit reports in a radius-three ball and free weight $12/5$ can yield a median at distance five in three dimensions. In the plane this is impossible.

The [technical notes](writeup/main.md) derive the test and the exact largest distance for a common radius. For equal weights the planar correction depends on the parity of the sample size. The proofs also quantify how closely a feasible configuration must approach tangency at the true threshold, including when $Q>0$.

## Proof map

The namespace is `Spatial`.

| Claim | Lean modules and selected results |
| --- | --- |
| Global minimum, free reports, equality of a radius with the proposed distance | [Reports](lean/Reports.lean) · `pooled`, `reduce_core` |
| From minima to unit forces in spherical caps | [Forces](lean/Forces.lean), [Caps](lean/Caps.lean) · `force_of_held`, `held_of_force`, `reach_caps` |
| Joint tangency and transverse reduction | [Projection](lean/Projection.lean), [Tangency](lean/Tangency.lean) · `push_excess`, `reach_tangent` |
| Realization of all polygon resultants | [Triangle](lean/Triangle.lean), [Arms](lean/Arms.lean) · `triangle_rotate`, `planar_arms` |
| Exhaustive dimension tests | [Space](lean/Space.lean), [Plane](lean/Plane.lean), [Dimensions](lean/Dimensions.lean) · `space_threshold`, `plane_threshold`, `line_threshold`, `dimension_split` |
| Quantitative bounds and equality | [Stability](lean/Stability.lean), [SharpContact](lean/SharpContact.lean) · `force_stability`, `strict_growth`, `sharp_contact`, `threshold_contact` |
| Common radius, partitions and parity | [Common](lean/Common.lean), [Parity](lean/Parity.lean) · `common_space`, `common_plane`, `sharp_radius`, `planar_partition`, `parity_threshold`, `uniform_space` |
| Concrete spaces and separating example | [Main](lean/Main.lean) · `real_alone`, `euclidean_plane`, `euclidean_frame`, `gap_example` |

## Background and scope

[Minsker, Lemma 2.1(a), equation (2.2), reprint p. 3 (2015)](https://arxiv.org/pdf/1308.1334#page=3) gives the Hilbert-space projection estimate for a common radius. [O’Rourke, Chapter 1, p. 5, Theorem 1.1 (2011)](https://beckassets.blob.core.windows.net/product/readingsample/3842090/9780521145473_excerpt_001.pdf#page=5) describes the classical annulus of robot arm endpoints. We formulated the unequal-radius reach and contact stability questions here. Our search through 2026-12-27 did not establish priority. These AI-assisted mathematical notes have not undergone peer review.

All ball bounds are inclusive. Lean stores the radius as $D r_i$, with $r_i=R_i/D$. Empty sets, zero weights, repeated locations and nonunique medians are permitted. Report positions may be chosen independently for each proposed point. The question concerns existence over those choices. It imposes no restrictions on the positions of the free reports and requires no probabilistic model.

## Verification

From the repository root with Lean 4.37.1 and [pinned Mathlib](../../mathlib-pin.txt) configured as in [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/spatial-median-cones
python -B tools/validate_repo.py --strict-clean
python -B studies/spatial-median-cones/scripts/check.py
```

The last command tests 410 profiles and 41,000 samples of directions. The numerical checks play no role in the proofs. See [Audit.lean](lean/Audit.lean), [kernel replay](verification/verification.txt), [axiom audit](verification/audit.txt), [Nanoda output](verification/nanoda.json) and [file hashes](verification/SHA256SUMS.txt).
