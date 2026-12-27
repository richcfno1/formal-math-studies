# Which scales fit inside a metric tight span?

Fix a finite metric space $X$ and a finite pattern $Y$. At which positive scales $s$ can we place a copy of $Y$ inside the tight span of $X$ with all its distances multiplied by $s$?

**Even one four-point pattern can have any prescribed finite set of positive scales.** Take two pairs, with distance 2 inside either pair and distance 3 across pairs. For any finite set $A$ of positive real numbers, including the empty set, we construct a finite tree metric on at most $4(|A|+1)$ labels whose tight span admits exactly the scales in $A$. In particular, fitting at one scale need not imply fitting at smaller scales.

## General results

- For nonempty finite sets, a host distance matrix and prescribed lower and upper distances on the pattern, `embedding_test` is an exact finite criterion. The upper distances must form a pseudometric. Lower requirements are arbitrary.
- When the pattern has a positive distance, `finite_spectrum` expresses all feasible nonnegative scales as a finite union of closed intervals, allowing singletons. `best_scale` proves attainment, including when the answer is zero.
- For a tree metric host and a pattern of at least three points with strict triangles, `tree_alternatives` gives a dichotomy. Star distances $d_{ij}=w_i+w_j$ for $i\ne j$, with $w_i\ge0$, admit a closed interval starting at zero. Every other such pattern admits only finitely many positive scales.
- The lifting theorem also gives a quantitative estimate for hosts with a four-point defect. If the host distances change by at most one, one can keep every upper requirement and reduce each lower requirement by two. A four-point example requires the full two units.

The [notes](writeup/main.md) explain the proofs and prior work. This self-posed problem was motivated by paired witnesses and coordinate crosses in [Jørgensen and Lang](https://arxiv.org/abs/2206.08153). The interval construction is finite but potentially very large. The study makes no claim of efficient enumeration or established priority.

## Lean map

All statements use the namespace `SpanScale`.

| Files | Results |
| --- | --- |
| [Geometry](lean/Geometry.lean), [Lowering](lean/Lowering.lean), [Cones](lean/Cones.lean) | Tight functions, simultaneous lowering and interpolation |
| [Pins](lean/Pins.lean), [Potential](lean/Potential.lean), [Routes](lean/Routes.lean) | Label certificates, difference constraints and finite affine tests |
| [Intervals](lean/Intervals.lean), [Spectrum](lean/Spectrum.lean) | Interval endpoints and attainment |
| [Lifting](lean/Lifting.lean), [Stars](lean/Stars.lean) | Near-tree estimates, exact trimming, star dichotomy |
| [Line](lean/Line.lean), [Cherries](lean/Cherries.lean), [Quartet](lean/Quartet.lean), [Gadgets](lean/Gadgets.lean) | Tree host construction and `arbitrary_spectrum` |
| [Transfer](lean/Transfer.lean), [SharpTransfer](lean/SharpTransfer.lean) | One-sided perturbation bound and sharpness |
| [Main](lean/Main.lean) | Sup distance, finite criterion and tree classification |

## Reproduction

Run these commands from the repository root with Lean 4.37.1 and the Mathlib revision in [metadata.json](metadata.json).

```sh
python -B studies/tight-span-scale-spectra/scripts/check.py
python -B tools/verify_study.py studies/tight-span-scale-spectra
python -B tools/validate_repo.py --strict-clean
```

The Python test needs only the standard library. No result of that test is assumed by Lean. The verifier compiles with warnings as errors, checks the [audit](verification/audit.txt) and performs [kernel replay](verification/verification.txt).

The additional [Nanoda record](verification/nanoda.json) lists 128 targets, source and tool hashes, configuration and results. To repeat this separate check, compile all modules in dependency order, prepend the isolated build directory to `LEAN_PATH` with the same dependencies, and run `leanexport Main --` followed by the target names in order. Pipe the unmodified output to `nanoda_bin config.json` with the recorded `config` object as that file.
