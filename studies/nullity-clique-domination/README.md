# A sharp inequality for nullity, clique number and domination

The sum of adjacency nullity, clique number and domination number can exceed graph order by an unbounded amount. Halving the coefficient of domination gives the sharp upper bound n+1.

The conjectured bound n+2 is tested on connected graphs. The corrected inequality applies to every nonempty graph without isolated vertices. For connected graphs of order at least two, η+ω+aγ ≤ n+b with a ≥ 0 holds universally exactly when a ≤ 1/2 and b ≥ 2a.

## Problem and status

Mustapha Aouchiche, Pierre Hansen. Electronic Journal of Graph Theory and Applications 5(2) (2017), 335–346. [On the nullity number of graphs, Conjecture 1 on p. 343](https://doi.org/10.5614/ejgta.2017.5.2.14).

**Disproved** · `unverified-novel`. Reviewed the journal and earlier GERAD statement and searched for Aouchiche–Hansen, nullity, clique and domination. No earlier refutation of this inequality was identified. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Answer.lean) is the starting point for the formalization. The main results are `Nullity.counterexample`, `Nullity.unbounded`, `Nullity.corrected`, `Nullity.sharp`.

- [`Definition.lean`](lean/Definition.lean) Defines adjacency nullity and states the original bound for connected graphs.
- [`Bound.lean`](lean/Bound.lean) Proves the half-coefficient inequality without isolated vertices.
- [`Answer.lean`](lean/Answer.lean) Establishes an unbounded violation and characterizes all admissible coefficients.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/nullity-clique-domination
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
