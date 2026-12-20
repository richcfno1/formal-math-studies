# A counterexample to ISI energy monotonicity for broom-like graphs

For fixed (q,a,t) = (5,6,1), the inverse sum indeg energy decreases by at least 227/1000 between steps one and two. Exact root bounds account for the full spectra of both 35-vertex graphs.

Both steps have positive k < a and preserve graph order by replacing leaves with handle vertices. The separate comparison that fixes the leaf count and changes the graph order remains outside the proof.

## Problem and status

F. Jamal, N. Chbili, M. Imran. Mathematics 13 (2025), Article 2346. [Conjecture 1, p. 8](https://doi.org/10.3390/math13152346).

**Disproved** · `unverified-novel`. Searched for q-broom-like graphs, inverse sum indeg energy and monotonicity and reviewed the source and the recorded dissertation abstract check. No earlier resolution of the fixed-order comparison was identified. Abstract searches may omit results in full texts. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Counterexample.lean) is the starting point for the formalization. The main results are `ISI.counterexample`, `ISI.strict_counterexample`, `ISI.reverse_gap`, `ISI.multiplicities`.

- [`BroomMatrix.lean`](lean/BroomMatrix.lean) Builds each weighted adjacency matrix from the arm graph and its vertex degrees.
- [`Intervals.lean`](lean/Intervals.lean) Certifies the real root intervals of the reduced polynomials.
- [`Counterexample.lean`](lean/Counterexample.lean) Uses the multiplicities and interval bounds to prove a strict energy loss.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/broom-isi-energy
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
