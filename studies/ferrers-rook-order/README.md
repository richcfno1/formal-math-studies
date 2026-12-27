# Convex order and sharp stability for Ferrers rook placements

How should one choose a Ferrers board of prescribed area in an \(n\times n\) square to maximize the number of \(k\)-rook placements? The same answer works for **every** \(k\). It also maximizes every convex cost of the hit count of a uniform permutation.

For column heights \(0\le b_0\le\cdots\le b_{n-1}\le n\), form the multiset \(M=\{b_i-i\}\). The upper extremizer has a unique multiset at each area. There is an integer \(d\) such that every entry below \(d\) is positive and occurs once, and every entry above \(d+1\) is nonpositive and occurs once. These two conditions characterize the optimum for each \(k\ge 2\) with positive maximum. Ties between board shapes occur.

More generally, spreading the shifted heights in convex order contracts the entire hit law in convex order. The proof gives the exact equality criterion for each cost. Away from the maximizing multiset, the variance falls by at least \(2/(n(n-1))\) for \(n\ge 2\). The first positive gap has an exact structural description and is attained for every \(n\ge 3\) at a suitable area.

* [Research notes and references](writeup/main.md) give the proof, conventions, examples and limits.
* [Lean entry point](lean/Main.lean) states `Rook.fixed_area`, `Rook.rook_bounds` and `Rook.rook_rigidity`. The [audit](lean/Audit.lean) covers all 104 named theorems.
* [Small-board checks](scripts/check.py) enumerate 4,706 boards through size seven. They require standard Python and have no role in the proof.

The classical root vector and product formula are due to Goldman, Joichi and White. The optimization, order reversal and sharp stability questions were developed in this study. Priority is unverified. These AI-generated notes have not been peer reviewed.

Run from the repository root with the pinned Lean toolchain and mathlib revision in [metadata](metadata.json).

```sh
python -B studies/ferrers-rook-order/scripts/check.py
python -B tools/verify_study.py studies/ferrers-rook-order
python -B tools/validate_repo.py --strict-clean
```

The [verification log](verification/verification.txt), [axiom audit](verification/audit.txt), [Nanoda replay](verification/nanoda.json) and [checksums](verification/SHA256SUMS.txt) accompany the sources. The local verifier rebuilds the Lean proof and runs `leanchecker`. Nanoda was run separately.
