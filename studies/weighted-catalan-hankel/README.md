# Hankel determinants of weighted Catalan transforms

The complex Catalan transform of the k-Fibonacci sequence has a Hankel determinant independent of k. The matrices of order n+1 have rank n when 3 divides n and full rank otherwise.

The first displayed transformed term forces F₁ = 1, resolving the inconsistent printed initial condition. The theorem uses the explicit finite sum with weights iʲ. The generating-function composition printed on p. 7 has a different linear coefficient.

## Problem and status

Ö. Deveci, A. G. Shannon. Journal of Integer Sequences 25 (2022), Article 22.4.6. [Conjecture 3, p. 10, using the finite sum on p. 6 and the matrix on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL25/Deveci/deveci5.pdf#page=10).

**Proved** · `unverified-novel`. Searched for the authors, complex-type Catalan transforms and the Hankel conjecture and reviewed the study’s comparisons with related transforms. Sivakumar and Vasanthi (INTEGERS 25, A22, 2025) analyze Jacobsthal recurrences. The accessible results gave no earlier proof of the k-Fibonacci formula. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `CatalanHankel.literal_conjecture`, `CatalanHankel.identify`, `CatalanHankel.rank_journal`, `CatalanHankel.normal_form`.

- [`Journal.lean`](lean/Journal.lean) Recovers the initial value and proves the determinant formula for the explicit journal matrix.
- [`Normal.lean`](lean/Normal.lean) Obtains a diagonal form for the weighted transform.
- [`Ranks.lean`](lean/Ranks.lean) Derives the exact rank and singularity pattern.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/weighted-catalan-hankel
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
