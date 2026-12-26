# Integer rent division under uncertainty, sharp rounding losses and price recovery

**Verdict — proved in Lean 4.** If a rent plan works with fractions of a cent, when can all rooms pay whole cents and still collect the prescribed total? Consider a fixed assignment of finitely many people to rooms, integer valuations, quasi-linear utility, nonnegative integer price floors, integer caps and an integer total. The same question makes sense when a single price plan has to withstand errors of up to $r$ cents in each person's valuation row, measured in $\ell^1$.

[Gangam, Taherijam and Vazirani, FSTTCS 2025, §4, Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.32/LIPIcs.FSTTCS.2025.32.pdf#page=5) study bounded real rents. [Peters, Procaccia and Zhu, NeurIPS 2022, §3, Proposition 3.1](https://papers.nips.cc/paper/2022/file/5a1a10c2c2c9b9af1514687bc24b8f3d-Paper-Conference.pdf#page=4) connect valuation errors to utility slack. We pose the integer, sharpness and inverse questions here.

## Results

Assume that the assignment supports the desired reserve at some price before imposing floors, caps and total. Group together rooms whose rent difference is the same at **every** such supporting price. Let $K$ be the largest group's size.

* The largest distance between consecutive attainable totals over all boxes is **$K$ cents**. The worst distance from a rationally feasible integer total to a feasible cent total in the same box is **$\lfloor K/2\rfloor$ cents**. Every group can be isolated to witness its own gap.
* Exact rounding works universally precisely when every other assignment loses strictly more welfare than $r$ times the number of people it moves. At zero reserve this means the assignment uniquely maximizes welfare.
* Even with ties, **one cent of reserve** always suffices to restore an exact total. A rational plan at reserve $r+1$ yields an integer plan at $r$, with the same bounds and total. The loss is sharp for every $n\ge2$.
* For a box containing at least one supporting price, attainable totals are an offset plus the sizes of upper sets of an explicit finite preorder. Conversely every positive-integer weighted upper-set spectrum can occur, even with room prices restricted to zero or one and at any chosen nonnegative integer reserve.
* Given a supporting baseline, a single adjustable floor reveals a histogram of implied comparison slacks. Allow a second floor to go up by one cent and a finite collection of **equality bits** recovers the complete supporting-price set. A three-room pair proves that single-floor observations alone can fail.

For example, suppose two rooms must pay the same rent, each between zero and one cent. Charging half a cent per room meets a one-cent total. Integer prices give only totals zero and two. The [technical note](writeup/main.md) shows how to find the corresponding obstruction in any supported market.

## Proof map

All declarations use namespace **Rent**. The [entry module](lean/Main.lean) assembles the rational and integer tests and the welfare criteria.

| Modules | Selected statements |
|---|---|
| [Margins](lean/Margins.lean), [Assignments](lean/Assignments.lean) | `robust_iff`, `transfer`, `fixed_assignment` |
| [Closure](lean/Closure.lean), [Box](lean/Box.lean) | `sweep_iff`, `intrinsic`, `box_iff` |
| [Moves](lean/Moves.lean), [Gaps](lean/Gaps.lean) | `tied_iff`, `bracket`, `isolate`, `gaps_iff` |
| [Grid](lean/Grid.lean), [Frontier](lean/Frontier.lean) | `interpolate`, `tolerance_iff`, `robust_discount` |
| [Separation](lean/Separation.lean), [Matching](lean/Matching.lean), [Main](lean/Main.lean) | `grid_iff`, `alternative`, `reserve_criterion`, `sole_optimum` |
| [Spectra](lean/Spectra.lean), [Replication](lean/Replication.lean) | `spectrum`, `realization` |
| [Probes](lean/Probes.lean), [Identification](lean/Identification.lean), [Extremes](lean/Extremes.lean) | `response_spec`, `unary_iff`, `recover`, `two_see`, `discount_sharp` |

## Scope and verification

The agent assigned to room $i$ is called agent $i$. Reports may be signed and need no row normalization. The uncertainty model uses integral reports. Fractional feasibility means a common rational grid of arbitrary positive denominator. The inverse experiment reads the minimum total **without upper caps**, relative to a known baseline. It identifies all implied differences, which need not identify the original reports. The unit-event and replication constructions can be large when amounts are encoded in binary.

These AI-assisted technical notes have not undergone peer review. The [metadata](metadata.json) lists related work and the limits of the literature search. Priority remains unverified. For reproduction from the repository root, use the [pinned verification environment](../../VERIFICATION.md).

```sh
python -B studies/envy-free-rent-frontier/scripts/crosscheck.py
python -B tools/verify_study.py studies/envy-free-rent-frontier
python -B tools/validate_repo.py --strict-clean
```

The [independent test](scripts/crosscheck.py) enumerates small prices and permutations. The [Lean audit](lean/Audit.lean) covers 164 declarations across 16 proof modules. See the [strict compilation and replay log](verification/verification.txt), [audit](verification/audit.txt), [independent Nanoda result](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt).
