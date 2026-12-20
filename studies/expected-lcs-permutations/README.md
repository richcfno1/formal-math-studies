# The smallest expected common subsequence length of i.i.d. permutations

A law on S₂₀₄₈₃₈₃ has expected longest common subsequence length at most 804 under two independent draws. The optimal order over all laws is n^(1/3).

Both samples follow the same arbitrary real probability law and the expectation includes equal pairs. Lean proves bounds for all laws and exhibits matching-order witnesses for large n. An argument for attainment by compactness lies outside these statements.

## Problem and status

Boris Bukh, Lidong Zhou. Israel Journal of Mathematics 213 (2016), 183–209. [Twins in words and long common subsequences in permutations, Conjecture 9, p. 4 of the author version arXiv:1307.0088](https://doi.org/10.1007/s11856-016-1323-8).

**Disproved** · `unverified-novel`. Reviewed the citation search and web results for Bukh–Zhou and i.i.d. permutations. Uniform optimality and conjugation-invariant laws are distinct problems. No earlier general counterexample was identified. The archived search reports incomplete OpenAlex and ProbXiv coverage. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Average.lean) is the starting point for the formalization. The main results are `Permutations.conjecture9_false`, `Permutations.small_expected`, `Permutations.lower`, `Permutations.cube_root_order`.

- [`Average.lean`](lean/Average.lean) Checks the witness distribution and contradicts the square-root bound.
- [`Bound.lean`](lean/Bound.lean) Constructs distributions at lengths up to an odd prime cube.
- [`Asymptotic.lean`](lean/Asymptotic.lean) Combines the triple lower bound with a prime interval argument for matching order.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/expected-lcs-permutations
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
