# Sharp robust sampling and stability for convex Lipschitz recovery

An unknown convex $1$-Lipschitz function on $[0,1]$ is sampled at fixed locations. Each reading has a known deterministic error bound. Up to $u$ readings can be erased with notice and $v$ others arbitrarily replaced without notice. How accurately can a rule reconstruct the whole function in uniform norm while preserving convexity and the Lipschitz bound?

**Proved in Lean 4.** A finite guarantee is possible exactly when $m>u+2v$, where $m$ counts sensors including repeats. With heterogeneous noise, feasibility reduces to finitely many tests after deleting up to $u+2v$ sensors. Each ordered cut of the remaining active sites needs a certificate using at most three sites. A rational example needs all three.

With a common noise bound $r$, put $h=u+2v+1$ and write $m=qh+w$ with $0\le w<h$ and $q\ge1$. For minimum spacing $\tau\in[0,1]$ satisfying $(m-1)\tau\le1$, the least uniform error is

$$r+\max\left\{(h-1)\tau,\ \frac{h\tau}{4},\
\frac{1+(h-w-1)\tau}{4q-2}\right\}.$$

* With repeats allowed, the excess above the noise level is $\rho=1/(4q-2)$. Distinct locations attain this same value exactly when $h=w+1$.
* For any prescribed location intervals there is an exact completion test and a greatest feasible design. A related formula gives the smallest uniform movement needed to repair an arbitrary array.
* With no spacing constraint, every design meeting $r+R$ for $R\ge\rho$ can be moved to an optimizer within the following sharp distance.

$$\max_{0\le k<q}\min\{1-(1+4k)\rho,\ (1+4k)(R-\rho)\}.$$

The initial slope is $4q-3$. The [technical exposition](writeup/main.md) includes the exact profile for constrained designs and a derivation of the three-site test.

## Source and scope

[Bonito et al., Sampling and reconstruction of convex functions (2026), equation (1.24), Theorem 2.2(iii) and Section 6](https://arxiv.org/pdf/2606.04190#page=8) provide the starting point, including a noiseless rate and a supremum construction for a height-bounded class. The robust questions in [Section 1](writeup/main.md) allow arbitrary vertical translation. They concern nonadaptive sampling in one dimension. The exact design optimization uses equal noise bounds, while the heterogeneous result tests fixed designs. The recovery rule is defined mathematically with no efficiency claim.

The [literature search](metadata.json) through 2026-12-27 had limited visibility of specialist indexes. Priority remains unverified. This is AI-assisted Apache-2.0 open-source code and exposition without peer review.

## Verification

[Main.lean](lean/Main.lean) gives the recovery threshold and connects the geometric theorems to reconstruction. [Audit.lean](lean/Audit.lean) prints 61 definitions and checks 99 statements. See the [audit output](verification/audit.txt), [kernel replay](verification/verification.txt) and [independent Nanoda check](verification/nanoda.json) of all 99 targets. The [exact experiments](scripts/check.py) are independent of the proof.

Run from the repository root with Lean 4.37.1 and the pinned Mathlib revision.

```sh
python -B tools/verify_study.py studies/convex-recovery-corruptions
python -B studies/convex-recovery-corruptions/scripts/check.py
python -B tools/validate_repo.py --strict-clean
```

For the optional independent check, add `--keep-build` to the verifier, make `leanexport` and `nanoda_bin` available on `PATH` and the pinned Mathlib available on `LEAN_PATH`, then run `python -B studies/convex-recovery-corruptions/scripts/replay.py`. Move the retained build outside the study before strict validation.
