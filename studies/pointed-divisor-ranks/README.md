# Divisor ranks, extremal classes and marked vertices on uniformly thickened trees

**Verdict — proved in Lean 4.** Let $G$ be a connected simple graph on $n$ vertices. In $mG$, each edge is replaced by $m\ge1$ parallel edges. How small can the degree of a divisor of rank at least $r$ be? How many classes attain this minimum? Can ranks measured by changing a divisor at marked vertices distinguish its class?

The [technical note](writeup/main.md) develops the answers from integer firing potentials. Two consequences illustrate what the degree alone misses.

* Take any tree on $n\ge3$ vertices with multiplicity $n+1$, and any tree on $n+1$ vertices with multiplicity $n$. They have the **same entire gonality sequence**. At rank two their numbers of minimum classes are **$n+1$ and $n+2$**, respectively.
* For $m\ge2$ on a tree, rank measurements at marked vertices determine every class of known degree exactly when **at most one vertex is unmarked**. Finite samples suffice. With two vertices unmarked, a single chip on one or the other defeats even complete one-point measurements.

## The sharp bound

Set $g_0=(n-1)(m-1)$ and

$$
A=\max\left(\{0\}\cup
\{(n-p)(m-t):1\le p\le n,\ 1\le t\le m,\ pt\ge r+1\}\right).
$$

For integral $r\ge0$, every rank-at-least-$r$ divisor on $mG$ has degree at least $g_0+r-A$. Every tree attains this value. For $n\ge2$ and $r\ge1$, a connected base containing a cycle attains it **if and only if**

$$
m\ge n\left\lfloor (r+1)/2\right\rfloor + ((r+1)\bmod 2).
$$

In that regime the constant divisor $r$ represents the only minimum class on a connected non-tree. Below the transition this study gives a strict lower bound for such bases. For example, at $m=r=1$ the independent finite check finds degree two for the four-cycle and three for the complete graph on four vertices.

For trees with $r<g_0$, each maximizing pair contributes $\binom{n+h-1}{h}$ classes, where $h=pt-r-1$. Contributions from different pairs are disjoint. For $r\ge g_0$, all $m^{n-1}$ classes at the minimum degree qualify. For example $n=m=r=4$ gives degree $11$ and eight classes, four from each orientation of a $2\times3$ rectangle.

## Provenance and scope

[Aidun, Dean, Morrison, Yu and Yuan, §5, pp. 13–14](https://arxiv.org/pdf/2002.07753#page=13) treat the first two gonalities of uniform banana paths. [Fessler, Jensen, Kelsey and Owen, Lemmas 3.2–3.3](https://arxiv.org/pdf/2306.11118#page=5) place these alongside the complete bipartite formula. We pose the extension and inverse questions here. The numerical connection to [Cools, D’Adderio, Jensen and Panizzut, Theorems 1.2 and 1.4](https://doi.org/10.5802/alco.47) is explained in the note.

Lean treats divisors supported on the finite vertex set. It allows signed coefficients and uses the integral Laplacian of the base multiplied by $m$. Metric graphs, arbitrary subdivisions and nonuniform edge multiplicities are outside the claims. Equivalence classes retain vertex labels. All statements about recovering a class assume its degree is known. The lower bound on the number of marks holds for a choice of marks required to work across all degrees.

These are AI-assisted, unreviewed research notes. [Metadata](metadata.json) records related results and search limits as of 2026-12-26. Priority remains unverified. In particular graph Riemann–Roch and the bipartite optimization have established precedents.

## Proof map

All names below belong to `Bundle`. The [audit](lean/Audit.lean) prints the definitions and checks the dependency set of every theorem.

| Lean module | Entry points | Content |
|---|---|---|
| [TreeFiring](lean/TreeFiring.lean), [Firing](lean/Firing.lean), [Classes](lean/Classes.lean) | `tree_lap`, `lap_tree`, `rank_exact`, `equivalent_iff` | Integral firing, transfers, rank definition and residue classes |
| [PacketDuality](lean/PacketDuality.lean), [Threshold](lean/Threshold.lean) | `packet_duality`, `packet_rank`, `tree_rank` | Exact costs and rank by a single threshold |
| [Rectangles](lean/Rectangles.lean), [Extremal](lean/Extremal.lean) | `transition_iff`, `degree_gap`, `universal_lower`, `tree_gonality` | Degree bound, equality and attainment |
| [Pivot](lean/Pivot.lean), [Rigidity](lean/Rigidity.lean) | `pivot`, `equality_iff`, `constant_unique` | Why equality forces a tree below the transition |
| [StarsBars](lean/StarsBars.lean), [Enumeration](lean/Enumeration.lean), [Transpose](lean/Transpose.lean) | `winnerEquiv`, `counts_order`, `rank_two_counts` | Classification, exact counts and transpose comparison |
| [Reflection](lean/Reflection.lean) | `score_reflection_general`, `rankValue_iff`, `riemann_roch` | Cycle correction and rank duality |
| [Twist](lean/Twist.lean), [Histogram](lean/Histogram.lean), [Pointed](lean/Pointed.lean) | `invert_score`, `pointed_data`, `sample_complete`, `resolving_iff` | Reconstruction and its obstruction |
| [Main](lean/Main.lean) | `minimum_and_count`, `transpose_sequence`, `rank_two_separation` | Combined statements and numerical checks |

## Reproduction

Use the repository [verification setup](../../VERIFICATION.md) and the pinned Mathlib revision. From the repository root run

```sh
python -B studies/pointed-divisor-ranks/scripts/crosscheck.py
python -B tools/verify_study.py studies/pointed-divisor-ranks
python -B tools/validate_repo.py --strict-clean
```

The [Python cross-check](scripts/crosscheck.py) uses exact cofactors of reduced Laplacians and enumerates effective classes and attacks. It is independent of the Lean proofs. The repository verifier compiles with warnings as errors and replays all 17 proof modules. See the [build log](verification/verification.txt), [audit output](verification/audit.txt) and [checksums](verification/SHA256SUMS.txt). The additional [Nanoda record](verification/nanoda.json) comes from a separate clean build and streamed export of all 201 targets. Its configuration and tool hashes are recorded there.
