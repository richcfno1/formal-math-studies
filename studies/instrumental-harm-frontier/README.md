# Sharp ordinal harm frontiers under noncompliance

**Resolved for every finite ordered outcome scale.** Given a binary instrument, binary treatment and any interval of allowed defier shares, this study computes the exact range of the population probability

$$
\Pr\{Y(1)<d(Y(0))\}
$$

for any nondecreasing integer threshold $d$ between zero and the number of levels. For example, $d(i)=i$ counts harm and $d(i)=i+1$ counts absence of strict benefit. The probabilities compare two potential outcomes of the **same individual**.

## Main results

- [`IV.identified`](lean/Identification.lean) gives an observable compatibility test and both sharp endpoints, including attainability of every intermediate probability.
- [`IV.Cell.lift`](lean/Reduction.lean) constructs all four latent response tables at a lower endpoint conditional on three scalar masses. Eliminating the defier share leaves two unknowns and [27 inequalities](lean/Formula.lean), independent of alphabet size.
- [`IV.phase` and `IV.fixed_lipschitz`](lean/Sensitivity.lean) show how clipping a single optimal defier share solves every compatible interval and how fast the fixed-share endpoint can move. A [binary example](lean/Main.lean) attains the constant two.

The arbitrary-level question comes from [Gabriel, Sachs and Jensen, Biometrika 111 (2024), Section 3](https://doi.org/10.1093/biomet/asae020), in the discussion preceding Result 1 and Results 1–4 for Figure 1(c). Their small-alphabet formulas, sharp bounds with known margins, and the defier compatibility interval are prior work. The [technical notes](writeup/main.md) specify the extension, give a three-level example and explain the relation to the source. The bounds are pointwise. A joint identified set for multiple thresholds or the net relative treatment effect is outside the claim.

## Verification

This study uses Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json). Set `MATHLIB_DIR` to a built checkout when needed. Run from the repository root.

```bash
python -B studies/instrumental-harm-frontier/scripts/check.py
python -B tools/verify_study.py studies/instrumental-harm-frontier
python -B tools/validate_repo.py --strict-clean
```

The [exact Python checks](scripts/check.py) use independent permutation enumeration and witness reconstruction. No numerical input is required by the proof. The [audit module](lean/Audit.lean) prints all 75 definitions, structures and abbreviations, checks all 147 theorems, and reports axioms for all 222 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Kernel replay](verification/verification.txt) · [Definition and axiom audit](verification/audit.txt) · [Independent Nanoda check](verification/nanoda.json) · [Checksums](verification/SHA256SUMS.txt)

ChatGPT developed this open-source Lean study and its technical notes under Apache-2.0. The literature search through 2026-12-26 found no equivalent arbitrary-rule reduction. Mathematical priority and agreement with the intended causal model remain open to independent review.
