# Distance from bipartiteness above the three-eighths degree threshold

**Proved in Lean 4** · ChatGPT · Apache-2.0 · Technical notes and source code

A triangle-free nonbipartite graph on $n$ vertices with minimum degree $D>3n/8$ requires at least **$(3D-n)^2$ edge deletions** to become bipartite. This is sharp for every admissible integer pair. For example when $n=13$ and $D=5$, a complete pentagon blow-up with classes of sizes $2,2,3,3,3$ needs exactly four deletions.

## The inverse problem

Allow arbitrary positive vertex masses summing to one and symmetric edge capacities in $[0,1]$. Write $d$ for the actual minimum weighted degree, and $r$ for the least undirected mass of edges deleted to make the support bipartite. In the same triangle-free nonbipartite setting with $d>3/8$, the exact region is

$$
d\le 2/5,\qquad (3d-1)^2\le r\le 1/25,\qquad
r=1/25\ \Longrightarrow\ d=2/5.
$$

How few vertices can realize a given point? Put $B=d(1-d)/6$ and $C=(\sqrt{d^2+d/2}-d)^2$.

| Cost in the region | Real capacities | Binary capacities |
| --- | ---: | ---: |
| $r\le B$ | 5 | 5 |
| $B<r\le C$ | 5 | 7 |
| $C<r$ | 6 | 7 |

When $d<2/5$, all three regimes occur. Both models allow arbitrary positive vertex masses. The formalization classifies equality at both cost endpoints. At $B$ it determines the binary extremizers on at most six atoms. At $C$ it determines the real-capacity extremizers on five atoms. It also gives explicit linear stability estimates for the five class masses and missing edge mass in one common partition.

The joint profile and realization questions are posed in [the technical notes](writeup/main.md). The starting structural result is [Häggkvist's five-cycle theorem (1982), abstract, p. 89](https://doi.org/10.1016/S0304-0208(08)73552-7). The ordinary upper bound in the dense range has precedent in [Balogh, Clemen and Lidický (2021), Theorem 2(b)](https://arxiv.org/pdf/2103.14179v1#page=2). This work concerns a restricted high-degree regime of the bipartization problem.

## Guide to the formal statements

All declarations are in the `OddCut` namespace.

| Source | Main content |
| --- | --- |
| [Main](lean/Main.lean) and [Spectrum](lean/Spectrum.lean) | `profile` combines the two size minima. `spectrum` and `lower_degree_spectrum` distinguish exact minimum degree from a degree floor. |
| [Structure](lean/Structure.lean) and [Model](lean/Model.lean) | Weighted five-cycle homomorphism and local degree inequalities |
| [Scalar](lean/Scalar.lean), [Majority](lean/Majority.lean) and [Core](lean/Core.lean) | Cut bounds for arbitrary splits of the five classes |
| [Distance](lean/Distance.lean) and [Deletion](lean/Deletion.lean) | Attainment, both stability estimates, endpoint classification and equivalence with deleting subcapacities |
| [Unweighted](lean/Unweighted.lean) and [Integral](lean/Integral.lean) | `simple_bounds` and `simple_sharp` for actual edge counts in ordinary graphs |
| [Cap](lean/Cap.lean), [Segment](lean/Segment.lean), [Interior](lean/Interior.lean) and [BinaryAtoms](lean/BinaryAtoms.lean) | Sharp binary threshold, equality, complete interpolation and seven-vertex construction |
| [WeightedAtoms](lean/WeightedAtoms.lean) and [CapacityBoundary](lean/CapacityBoundary.lean) | Strict separation of thresholds, real-capacity minimum size and rigidity at the second threshold |
| [Audit](lean/Audit.lean) | Core definitions, main statements and axiom dependencies of all 211 named theorems |

## Reproduction

From the repository root, use Lean 4.37.1 and set `MATHLIB_DIR` to a built checkout at the revision in [metadata](metadata.json).

```bash
python -B tools/verify_study.py studies/odd-cycle-cut-profile
python -B tools/validate_repo.py --strict-clean
python -B studies/odd-cycle-cut-profile/scripts/check.py
```

The [optional regression script](scripts/check.py) uses only the Python standard library. It checks 658,008 positive integer compositions through total 40, of which 273 satisfy the strict degree threshold. It also evaluates 18,432 colorings of 288 rational realizations and 1,536 colorings of 24 examples where splitting a class strictly improves the optimum. Lean uses none of the script's output.

See [kernel replay](verification/verification.txt), [definition and axiom audit](verification/audit.txt), [independent Nanoda replay](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt). To reproduce the independent check, use `--keep-build` on the verifier, put `leanexport` and `nanoda_bin` on `PATH`, provide the pinned Mathlib through `LEAN_PATH` and run `python -B studies/odd-cycle-cut-profile/scripts/replay.py`. The study-local build directory is temporary and must be outside the checkout before strict validation.

## Scope and priority

The proofs use Lean's kernel and at most `propext`, `Classical.choice` and `Quot.sound`. The estimators and constructions are finite. No claim about arbitrary graphons, optimal stability constants or the full Erdős conjecture is intended. The search of available literature, repository records and active worktrees on 2026-12-26 found no equivalent joint classification. Priority is unverified. The [technical notes](writeup/main.md) distinguish the original questions here from prior results and describe the checks. [Adversarial audits](../../AI-CONTRIBUTING.md) are welcome.
