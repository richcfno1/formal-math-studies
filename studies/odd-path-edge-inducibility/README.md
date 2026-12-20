# Induced paths of odd order and optimal cycle blow-ups

Alternating blow-ups of even cycles disprove the proposed edge-inducibility constant for each odd path order k ≥ 9. The construction attains the exact maximum within the specified cycle blow-ups at the indicated budgets.

Copies count vertex sets. For k = 2r−1 and 2rt edges, alternating part sizes t and 1 yield r(t+1)t^(r−1) induced paths. The k = 5 and 7 cases and the true optimum for arbitrary graphs are left open.

## Problem and status

Y. Wang, X. Zhao, M. Lu. Electronic Journal of Combinatorics 33(2) (2026), P2.17. [Conjecture 10, p. 4, numbered 1.10 in the preprint](https://doi.org/10.37236/14422).

**Disproved** · `unverified-novel`. Searched for edge inducibility, odd paths, Wang, Zhao and Lu and reviewed the paper’s comparison with arXiv:2509.24064. That counterexample concerns the even-order conjecture. No resolution of the odd-order assertion was found in the indexed results. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Refutation.lean) is the starting point for the formalization. The main results are `OddPaths.counterexample`, `OddPaths.fails`, `OddPaths.alternating_best`, `OddPaths.alternating_only`.

- [`PathGraph.lean`](lean/PathGraph.lean) Encodes the edge budget and counts vertex sets inducing paths.
- [`Optimal.lean`](lean/Optimal.lean) Optimizes the count among positive-part cycle blow-ups.
- [`Rigidity.lean`](lean/Rigidity.lean) Classifies the maximizing part sizes.
- [`Refutation.lean`](lean/Refutation.lean) Uses the persistent excess in the leading term to refute the asserted asymptotic.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/odd-path-edge-inducibility
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
