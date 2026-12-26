# Exact dissipation range at fixed single-edge response

**Verdict — resolved for the parallel-path network below.** Even full knowledge of every stationary occupation as a function of one rate multiplier leaves room for arbitrarily large dissipation. Two hidden paths already suffice. The excess as a function of the multiplier is constrained to an explicit cone, and every point of that cone is realized by positive rates.

## Fixed data and answer

Two terminals are connected by a driven edge and by $n$ separate paths of length two. Fix positive reference masses $p$, a capacity $k>0$, $0<l<h$ and one interpolation fraction $0<f_i<1$ per path. At drive $t\ge0$ multiply the reference masses at the low terminal, high terminal and internal vertex $i$ respectively by

$$
 a=1+tl,\qquad b=1+th,\qquad m_i=(1-f_i)a+f_i b.
$$

Divide by their total $Z(t)$ to obtain the prescribed stationary probabilities. The driven rates, from low to high and back, are $tkh/p_L$ and $tkl/p_H$. All other rates must be strictly positive and independent of $t$.

For $n\ge2$, the full set of stationary entropy production functions is

$$
 \sigma(t)=\frac{k(b-a)\log(h/l)+U+tV}{Z(t)},\qquad
 (U,V)=(0,0)\quad\text{or}\quad U>0,\ lU<V<hU.
$$

For one path only the origin occurs. The minimum means that the background at $t=0$ is reversible. A pair of probability vectors parametrizes every admissible background, and their two ordered relative entropies determine $U,V$. The notes give a complete synthesis by a scalar fixed point, a two-measurement compatibility test, and a stability estimate for the minimum.

If the ratio of the two products of rates along each hidden path, after cancellation of the endpoint mass factor, is restricted to $[1/R,R]$ for $R>1$, the extra numerator is bounded above by

$$
 k(a+b)\frac{R-1}{R+1}\log R.
$$

One network attains this at all $t$. Equality at one $t$ requires every path ratio to be an endpoint. See [the technical notes](writeup/main.md) for the precise ratio and proofs.

## Provenance and limits

[Owen, Gingrich and Horowitz, equations (10) and (16)](https://jaowen.github.io/papers/universal_thermo_bounds_2020.pdf) study single-edge perturbations. The fixed-response synthesis problem is posed here. The effective affinity, general joint range for two information divergences, and scalar divergence bounds have prior literature detailed in the notes and [metadata](metadata.json).

Lean treats finite stationary flux equations, proves uniqueness under normalization, and uses the edge entropy production functional. The notes translate the flux variables into rates. No transient law, general topology, or experiment with measurement noise is claimed. Priority remains unverified. These are Apache-2.0 technical notes without peer review.

## Proof map

All declarations use the namespace `Kinetic`.

| Module | Mathematical content |
| --- | --- |
| [Channels](lean/Channels.lean) | `two_tests`, `parametrization` and `build_injective` classify networks |
| [Stationary](lean/Stationary.lean) | `mass_one`, `fit_stationary` and `stationary_unique` |
| [BinaryShift](lean/BinaryShift.lean), [Binary](lean/Binary.lean) | Compact interval fixed point and `binary_realization` |
| [Divergence](lean/Divergence.lean) | Nonnegativity, equality and the two-point KL range |
| [Production](lean/Production.lean) | `production_identity` and `sharp_floor` |
| [Realization](lean/Realization.lean) | `realize_kl`, `line_region` and `full_range` |
| [Bounded](lean/Bounded.lean) | `chord_gap`, `kl_ceiling` and `extremizers` |
| [Stability](lean/Stability.lean) | `reversible_stability`, `balanced_base` and `one_path` |
| [Main](lean/Main.lean) | `all_drives`, `two_readings`, `observational_equivalence`, `capped_envelope`, `simultaneous_extrema` and `four_states` |

## Reproduction

From the repository root with the pinned Lean and Mathlib toolchain available, run

```sh
python -B tools/verify_study.py studies/kinetic-response-extrema
python -B tools/validate_repo.py --strict-clean
```

See [Audit.lean](lean/Audit.lean), [kernel replay](verification/verification.txt), [axiom audit](verification/audit.txt), and [checksums](verification/SHA256SUMS.txt). The [Nanoda record](verification/nanoda.json) gives the separate export targets and checking configuration. With compiled modules on `LEAN_PATH`, execute `leanexport Main --` followed by those targets, redirect to `proof.ndjson`, write the record's `config` as `config.json`, then run `nanoda_bin config.json`. The export stays outside this repository.
