# Extremal distances from the smallest independence root

**Resolved for the two distance problems formulated here.** How close can another root of a connected graph's signed independence polynomial come to its first positive root? Allowing a complex competitor or requiring a positive real competitor gives the same first two terms on the logarithmic scale.

For a finite simple connected graph $G$, put

$$
I(G,z)=\sum_{J\text{ independent}}(-z)^{|J|}.
$$

Write $\beta$ for its unique root of smallest modulus. It is positive and simple. For each $n\ge32$, take three separate minima over connected graphs of order $n$ and roots $z\ne\beta$.

| Minimum | Quantity | Competitors |
| --- | --- | --- |
| $r_n$ | $z-\beta$ | positive real |
| $d_n$ | $\lvert z-\beta\rvert$ | complex |
| $m_n$ | $\lvert z\rvert-\beta$ | complex |

[The main theorem](lean/Main.lean) proves attainment, $0<m_n\le d_n\le r_n$, and the following bounds with natural logarithms. Put $C_n=n(\log n-\log\log n)$.

$$
|2\log r_n+C_n|\le12n,\qquad |2\log d_n+C_n|\le12n,
\qquad \frac{C_n-12n}{2}\le-\log m_n\le C_n+12n.
$$

Thus the leading constant for the **difference of moduli** remains between $1/2$ and $1$. The construction gives witnesses for both parities. No classification of exact minimizing graphs is claimed.

## A concrete example

Start with a path of 41 vertices. Replace each endpoint by a clique of size 11, the middle vertex by a clique of size 2, and join consecutive cliques completely. The resulting 62-vertex graph has two positive roots within a single interval of width $1/30250000000000000000$ around $10/121$. The proof uses a sign change on each side of the centre. [A rational-arithmetic check](scripts/check_examples.py) also evaluates the chain directly.

## Source and scope

[Prakash and Sharma, FSTTCS 2025](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.48) define the signed polynomial in (1) and give quantitative root bounds in Theorems 1.1 and 2.1. Their [preprint, end of Section 5](https://arxiv.org/pdf/2510.09197#page=18) already addresses diameter dependence. This study asks for the extremal scale at fixed order. The algorithmic question in their Section 7 remains open here.

For each root $z\ne\beta$ and any integer upper bound $D$ on the diameter, the proofs give

$$
4 n^2 |z-\beta|^2\ge\beta^{D+3},
\qquad 36 n^3 (|z|-\beta)\ge\beta^{D+3}.
$$

They also give a weighted version, a test involving only one- and two-vertex deletions, and a sharp residual estimate on the closed Shearer polydisc. See the [technical notes](writeup/main.md) for derivations, limits and related work. The literature check on 2026-12-26 did not locate the two-term extremal distance estimate. Priority is unverified. These AI-assisted notes have not been peer reviewed.

## Proof map

All declarations below are in the `Shearer` namespace.

| Lean files | Selected declarations |
| --- | --- |
| [Gas](lean/Gas.lean), [Deletion](lean/Deletion.lean), [Boundary](lean/Boundary.lean), [Simplicity](lean/Simplicity.lean) | `Z`, `Z_insert`, `boundary_exists`, `ray_derivative`, `ray_simple` |
| [Angular](lean/Angular.lean), [Sharp](lean/Sharp.lean) | `phase_norm`, `exponent_sharp`, `constant_sharp` |
| [PathBound](lean/PathBound.lean), [Distance](lean/Distance.lean), [Reinsert](lean/Reinsert.lean) | `cross_route`, `nearest_route`, `diameter_returns`, `pair_return`, `return_pair` |
| [Thinning](lean/Thinning.lean), [Layers](lean/Layers.lean), [Annulus](lean/Annulus.lean) | `thinning`, `local_gap`, `pair_gap`, `weighted_gap` |
| [Separation](lean/Separation.lean), [Degree](lean/Degree.lean), [Corridor](lean/Corridor.lean) | `first_exists`, `complex_separation`, `degree_first`, `closed_corridor` |
| [Blowup](lean/Blowup.lean), [TunnelGraph](lean/TunnelGraph.lean), [SuperTransfer](lean/SuperTransfer.lean), [Tunnel](lean/Tunnel.lean), [Examples](lean/Examples.lean) | `blow_Z`, `path_factor`, `half_sandwich`, `path_tunnelling_scaled`, `bar_roots` |
| [Extremes](lean/Extremes.lean), [EnvelopeLog](lean/EnvelopeLog.lean), [Rates](lean/Rates.lean) | `plane_envelope`, `envelope_upper`, `log_envelope`, `modulus_rate` |
| [Attainment](lean/Attainment.lean), [Main](lean/Main.lean) | `plane_min`, `modulus_min`, `gap_min`, `extremal_gaps` |

## Reproduce

From the repository root with Lean 4.37.1 and the [pinned Mathlib revision](../../mathlib-pin.txt) built as in [VERIFICATION.md](../../VERIFICATION.md), run

```sh
python -B tools/verify_study.py studies/shearer-boundary-rigidity
python -B tools/validate_repo.py --strict-clean
python -B studies/shearer-boundary-rigidity/scripts/check_examples.py
```

The last command is an optional check with the Python standard library. An additional [numerical scan](scripts/small_graphs.py) uses `mpmath` at 55 decimal digits. Running `python -B studies/shearer-boundary-rigidity/scripts/small_graphs.py` checks the two bounds and the insertion inequality on all 27,475 connected labeled graphs of orders 2 through 6. Neither script supplies data to Lean.

[Audit.lean](lean/Audit.lean) prints definitions, checks statements and reports dependencies for all 172 theorems. The [build log](verification/verification.txt), [audit output](verification/audit.txt), [independent Nanoda record](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt) document the checks.
