# Prime clusters and simultaneous divisibility of binomial coefficients

For fixed b,h ≥ 1, k ≥ 0 and A ≥ 2, infinitely many n make h(bn−k) a positive divisor of every binomial coefficient choose(an,n) with 2 ≤ a ≤ A.

The specialization b = a−1 and h = 1 recovers the conjecture. Strict positivity of the shifted divisor is explicit. The result concerns infinitude and makes no density assertion.

## Problem and status

C. Ballot. Journal of Integer Sequences 21 (2018), Article 18.6.5. [Unnumbered conjecture immediately before Theorem 16, p. 15](https://cs.uwaterloo.ca/journals/JIS/VOL21/Ballot/ballot30.pdf#page=15).

**Proved** · `unverified-novel`. Reviewed Ballot’s restricted result in Theorem 16 and the original search record on shifted central binomial coefficients. Searching for Ballot, Pomerance and shifted Fuss–Catalan divisibility found no prior solution for every shift in the indexed results. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/BallotResult.lean) is the starting point for the formalization. The main results are `Ballot.conjecture`, `Ballot.conjecture_nat`, `Ballot.strengthened`.

- [`Selection.lean`](lean/Selection.lean) Selects two groups of primes with the required spacing and product constraints.
- [`Carry.lean`](lean/Carry.lean) Establishes prime-power divisibility via carries in base p.
- [`BallotResult.lean`](lean/BallotResult.lean) Identifies the identity-sequence nomial with the ordinary binomial coefficient and specializes the simultaneous theorem.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/shifted-fuss-catalan-divisibility
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
