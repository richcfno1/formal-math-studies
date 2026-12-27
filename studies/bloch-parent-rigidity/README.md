# Correlations, uniqueness and stability for triple qubit parents

**Proved in Lean.** Three unbiased binary observables specify three signed marginal expectations. Suppose calibration also measures all three pair correlations on the maximally mixed state. When do these six data determine all eight effects of a joint measurement?

For a qubit, an effect acts on the Bloch ball by $u\mapsto p+\langle y,u\rangle$. The proofs work on any real inner product ball, with concrete sharpness examples in dimension three.

* The correlations fix the masses of the four antipodal pairs. A quadratic maximization over just four probability weights decides whether a parent exists. A maximizing weight vector recovers a feasible center whenever one exists.
* For positive pair masses a parent is **unique** exactly at a common contact of all four balls with a balancing certificate and a nonzero unweighted sum of contact directions. If a mass is zero, it fixes the center and at most one other ball may have slack for uniqueness.
* Scale all three marginal vectors by $s\in[0,1]$ while retaining the correlations. At a unique parent with positive pair masses, the imbalance between opposite outcomes at the center is $O((1-s)^{1/4})$. A strictly positive contact certificate improves the bound to $O((1-s)^{1/2})$. Explicit qubit families attain both orders.

[Technical note and proofs](writeup/main.md) · [Main Lean statements](lean/Main.lean) · [Audit](lean/Audit.lean)

| Step | Declarations in `JointReadout` |
| --- | --- |
| Affine probabilities, positivity and three marginal contrasts | [Effects](lean/Effects.lean) · `ball_iff`, `effects_iff`, [Readout](lean/Readout.lean) · `from_parent`, `balls` |
| Feasibility and visibility threshold | [Certificate](lean/Certificate.lean) · `maximum`, `recover`, `certificate`, [Boundary](lean/Boundary.lean) · `visibility` |
| All tight parents and the effect of slack | [Rays](lean/Rays.lean) · `radial_iff`, [Rigidity](lean/Rigidity.lean) · `free_t`, `rigidity` |
| Calibrated tests including zero masses | [Main](lean/Main.lean) · `test`, `unique`, `missing` |
| Noise stability and sharpness | [Noise](lean/Noise.lean) · `strict_rate`, [Rates](lean/Rates.lean) · `fourth_rate`, [Main](lean/Main.lean) · `observed_rate`, [Sharp](lean/Sharp.lean) · `edge_sharp`, `interior_sharp` |

The question is posed here using the joint measurement coordinates of [Yu and Oh, Theorem 4 and equations (s.21)–(s.22)](https://arxiv.org/pdf/1312.6470#page=8). The observables are labelled. The analysis permits all their joint tables, with pair correlations fixed only at the center. It does not prescribe pair probabilities at every state. The formalization uses the affine ball model directly. Priority is unverified and the work has no independent human review.

The independent [rational tests](scripts/check.py) examined 400 tables, including repeated centers and missing pairs, and 802 perturbations on the two sharpness curves.

## Reproduction

Use Lean 4.37.1 with the Mathlib revision in [metadata](metadata.json). From the repository root run

```sh
python -B tools/verify_study.py studies/bloch-parent-rigidity
python -B tools/validate_repo.py --strict-clean
python -B studies/bloch-parent-rigidity/scripts/check.py
```

The [verification log](verification/verification.txt) covers compilation and leanchecker replay of 12 modules. The [audit report](verification/audit.txt) includes the core definitions, principal statements and axiom dependencies of all 79 results. See also the [checksums](verification/SHA256SUMS.txt).

The optional [Nanoda replay](verification/nanoda.json) covered 79 theorem targets with 21,125 declarations including dependencies. Put `leanexport` and `nanoda_bin` on PATH. In a disposable checkout retain the verifier build with `--keep-build`, then from the pinned Mathlib checkout run `lake env python -B /absolute/path/to/studies/bloch-parent-rigidity/scripts/replay.py`. The build directory must be outside the study for strict validation.
