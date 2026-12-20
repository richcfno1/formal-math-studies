# Positive lower densities of first hits for the prime-power map

At least half of every initial segment of length at least two reaches a prime power. Every individual first-hit value, including one, occurs with positive lower density.

The initial state counts as the first term of the orbit. Both negative-power decay and convergence to zero fail. The bounds do not assert existence of the individual frequency limits or determine a limiting ratio of mean times.

## Problem and status

Steven, Jonathan Hoseana. Journal of Integer Sequences 24 (2021), 21.2.2. [The Prime-Power Map, Conjecture 19 on p. 19](https://cs.uwaterloo.ca/journals/JIS/VOL24/Hoseana/hoseana4.pdf#page=19).

**Disproved** · `unverified-novel`. Checked the orbit and density definitions against Conjecture 19 and searched for first hits, attractors and prime-power-map densities. The preprint and A336825 are related records. No prior disproof or equivalent density theorem was found in the consulted material. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Conjecture.lean) is the starting point for the formalization. The main results are `PrimeMap.refuted`, `PrimeMap.not_sparse`, `PrimeMap.half_sharp`, `PrimeMap.frequency_lower`, `PrimeMap.density_upper`, `PrimeMap.mean_bound`.

- [`Orbit.lean`](lean/Orbit.lean) Defines the map and characterizes the earliest visit to one or a prime power.
- [`Count.lean`](lean/Count.lean) Proves the uniform one-half lower bound and its sharpness.
- [`Fibres.lean`](lean/Fibres.lean) Gives positive prefix bounds for each first-hit value.
- [`Conjecture.lean`](lean/Conjecture.lean) Rules out both zero density and the stated negative-power asymptotic.
- [`Residence.lean`](lean/Residence.lean) Relates first-hit values to the difference of stopping times.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/prime-power-map-first-hits
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
