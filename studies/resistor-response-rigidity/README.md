# Scalar shunt tomography with erasures and corrupted readings

**Verdict — proved in Lean 4.** A finite resistor network has one driven terminal, ground and $n$ labelled taps. At each tap we can attach a known conductance to ground. Each experiment returns just the current at the driven terminal. The conductance from the drive to every tap must be positive. All other conductances may vanish.

The first stage measures the open circuit, each unit shunt, and every pair of unit shunts. These $1+n+\binom n2$ exact readings determine the response to **every** pattern of zero and unit shunts. They can still leave the internal conductances ambiguous. Even networks built entirely from independent arms exhibit this ambiguity.

The second stage calibrates with intermediate shunts. An experiment specifies a mask of taps receiving a load strictly between zero and one. All other taps receive arbitrary specified binary loads. To test a family of masks, put signs $+,-,0$ on the taps, using at least one nonzero sign. Count masks that see exactly one kind of nonzero sign. Let $d$ be the least such count over all signings.

* A design guarantees unique recovery for all allowed intermediate settings despite $e$ erased and $f$ arbitrarily replaced calibration readings **if and only if** $e+2f<d$. Necessity here means that a failing design has some bad settings.
* For pair masks with a common intermediate setting on both taps in each row, the criterion is exact for each fixed choice of those settings.
* Measuring every unordered pair once gives $d=n-1$ for $n\ge5$. Five taps therefore suffice to illustrate simultaneous correction of one erasure and one replacement. Two replacements can defeat that design.

The [technical notes](writeup/main.md) derive the binary invariant, the sharpness construction and the distance formula. The [audit](verification/audit.txt) displays the formal statements. The theorem concerns exact identifiability and adversarial replacements at the second stage. It gives no guarantee against noise in the first stage or small errors in every reading.

## Research context

[Philipp del Hougne, arXiv:2403.08074v1, Supplement SII, equations (S2)–(S3)](https://arxiv.org/html/2403.08074v1) studies changing the load on an inaccessible port in a general reciprocal system. Our question concerns a specific real one-source model. It asks which masks force recovery uniformly over passive circuit parameters, intermediate settings and limited corruption. We formulated this extension here. The qualitative signing criterion has classical antecedents in [Brualdi and Shader, Chapter 2](https://doi.org/10.1017/CBO9780511574733.003). The proof shows why the same test appears in a nonlinear measurement model and why physical networks attain its obstructions.

The literature search through 2026-12-26 did not establish priority. The study has not been peer reviewed. The source and search record are in [metadata.json](metadata.json).

## Proof map

All declarations below are in `Shunt`.

| Module | Main declarations | Role |
| --- | --- | --- |
| [Circuit](lean/Circuit.lean) | `nodal_surjective`, `volt_bounds`, `response_diff` | Solvability, positivity, finite changes of load |
| [Green](lean/Green.lean) | `green_action`, `kernel_flow`, `contrast_eq` | Normalized Green matrix and two-network comparison |
| [Binary](lean/Binary.lean) | `binary_iff`, `match_iff`, `recover` | Exact binary invariant and recovery given open voltages |
| [Continuity](lean/Continuity.lean) | `lipschitz`, `continuous_blend` | Interpolation without differentiating an inverse |
| [Masks](lean/Masks.lean) | `mixed_interval`, `forced_iff` | All possible sign obstructions for a fixed pair |
| [Twins](lean/Twins.lean) | `star_match`, `star_distinct`, `duo_exact` | Realizable obstructions and equal-setting cancellation |
| [Distance](lean/Distance.lean) | `attain_distance`, `universal_distance`, `pair_distance` | Exact design distances |
| [Errors](lean/Errors.lean) | `confusable_iff`, `correction_distance` | Erasures and arbitrary replacements |
| [Complete](lean/Complete.lean) | `count_formula`, `all_pairs_coverage` | Counting the forced unordered pairs |
| [Main](lean/Main.lean) | `universal_correction`, `pair_correction`, `complete_radius`, `five_taps`, `no_leak` | Calibration theorems and special cases |

## Reproduction

Use Lean 4.37.1 and the pinned Mathlib revision from the repository. Run these commands at the repository root.

```sh
python -B studies/resistor-response-rigidity/scripts/sanity.py
python -B tools/verify_study.py studies/resistor-response-rigidity
python -B tools/validate_repo.py --strict-clean
```

The rational checks use Python’s standard library and do not enter the proof. The repository verifier performs strict compilation and kernel replay. The separate [Nanoda record](verification/nanoda.json) lists all export targets, hashes and the three permitted axioms. To repeat that additional check, compile the listed modules into an isolated build directory, put it first on `LEAN_PATH` with the pinned Mathlib dependencies, and run `leanexport Main --` followed by all target names from the record. Pipe the unmodified bytes to `nanoda_bin` using the record’s `config` object saved as a JSON file. The standard verifier does not repeat that additional check.

Licensed under the repository’s [Apache 2.0 license](../../LICENSE).
