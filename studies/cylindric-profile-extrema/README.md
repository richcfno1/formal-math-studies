# Sharp coefficient extrema for cylindric partition profile products

**Verdict — proved in Lean 4.** Place $k>0$ marks and $h>0$ holes on a circle of $N=k+h$ sites. For each forward distance $1\le d<N$, let $m_d$ count the marks whose target is a hole. Put $m_N=1$. Which arrangements minimize or maximize each coefficient of

$$
F(X)=\prod_{j\ge0}\prod_{d=1}^N(1-X^{jN+d})^{-m_d}\,?
$$

The same two arrangements work at **every** degree. One block of consecutive marks minimizes. The marks at $\lfloor iN/k\rfloor$, $0\le i<k$, maximize. At a fixed rank $r$, measure the forward distances from each mark to the $r$-th next mark. A profile is **balanced** if these distances differ by at most one at every rank.

Write $M=\lfloor N/2\rfloor$. The precise equality tests include the following.

| Question | Lean result |
|---|---|
| When does a single coefficient detect a consecutive block? | At every degree $n\ge3$. A non-block can tie at $n=2$. |
| When does a single coefficient detect balance? | At every $n\ge M-1$, except possibly $2n=N$ with $\min(k,h)=2$. |
| Can these exceptions occur? | For each $N\ge4$, two marks separated by $M-1$ sites in forward distance tie the maximum exactly for $n<M-1$ or $2n=N$. This profile is unbalanced. |
| How much of a series determines the full spectrum? | The coefficients in degrees $0$ through $M-1$ suffice. The same two-mark family proves optimality uniformly in the color counts. |

For arbitrary pairs, an integrated multiplicity comparison implies coefficientwise comparison. The formalization gives an exact equality criterion at **each** degree for such a pair, including the exceptional degrees above. See [the proof and examples](writeup/main.md).

## Source and scope

The product is the right side of [Alexei Borodin, *Periodic Schur process and cylindric partitions*, section 5, Proposition 5.1, p. 41](https://arxiv.org/pdf/math/0601019#page=41). Borodin identifies it with the generating function by norm for cylindric partitions of a fixed marked profile. The extremal question was formulated for this study. The Lean proof starts from the product, proves the connection between binary supports and the rank representation, and establishes the coefficient results. Interpreting these results as counts of cylindric partitions uses Borodin's theorem externally. No proof of the Schur process identity is included.

Both colors must occur. Degrees include zero. A one-site color gives a profile which is both packed and balanced. Equality of spectra is weaker than equality of labeled profiles. No assertion of global priority or peer review is made. A search through 2026-12-26 located related results on asymptotics and balanced sequences. Search coverage and access limits are recorded in [metadata](metadata.json).

## Proof map

All names use namespace `Cylinder`. The entry point is [Main.lean](lean/Main.lean).

| Modules | Main declarations | Role |
|---|---|---|
| `CylWords`, `Main` | `word_support`, `word_realization`, `word_extrema`, `source_example` | Both representations, direct support inequality and Borodin's seven-site check |
| `CylGeometry`, `CylSpectrum` | `gap_sum`, `spectral_identity` | Periodic ranks and integrated cross-color multiplicities |
| `CylHinges`, `CylEnds` | `low_rigid`, `high_rigid`, `balanced_iff`, `packed_iff` | Extremal spectra and rigidity |
| `CylEuler`, `CylBlocks`, `CylOrder` | `spread_identity`, `row_seed`, `compare_two`, `compare_one` | Series positivity under integral convex order |
| `CylCutoff`, `CylExtrema` | `stable`, `first_change`, `comparison`, `extremes` | Finite truncation, order transfer and global inequalities |
| `CylRange`, `CylPeriod` | `mirror_pot`, `period_bound` | Reflection and a constraint on missing residues |
| `CylSupply`, `CylThreshold` | `spare_pair`, `strict_hinge`, `half_test` | Strict coefficients for every comparable pair |
| `CylLocal`, `CylEquality` | `delta_local`, `tie_test`, `packed_test`, `finite_inversion` | All-degree equality test and spectrum recovery |
| `CylParity`, `CylSharp` | `middle_strict`, `maximum_test`, `sharp`, `lower_two` | Parity refinement and matching constructions |

## Reproduction

Use Lean `v4.37.1` and a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. If the tools are outside the repository's standard locations, set `LEAN_BIN_DIR` to the Lean binary directory and `MATHLIB_DIR` to the Mathlib checkout. From the repository root run

```sh
python -B studies/cylindric-profile-extrema/scripts/check.py
python -B tools/verify_study.py studies/cylindric-profile-extrema
python -B tools/validate_repo.py --strict-clean
```

The Python test is independent of the proof. [Audit.lean](lean/Audit.lean) prints the definitions and checks dependencies for all 149 theorem declarations. The verifier compiles all 19 proof modules with warnings treated as errors and replays them with `leanchecker`.

The additional [Nanoda record](verification/nanoda.json) includes the targets, configuration and hashes from a separate run. To repeat that check, compile the modules in the order given in `metadata.json` into an external build directory on `LEAN_PATH` with the Mathlib paths, then in a temporary directory run `leanexport Main --` followed by the theorem names from `targets`, redirecting its binary output to `proof.ndjson`. Save the record's `config` object as `config.json` and run `nanoda_bin config.json`. The independent check covered 9,902 declarations including dependencies.
