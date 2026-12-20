# Dense counterexamples for fractional vertex cover reliability

With t missing edges and 3 ≤ t ≤ n − 2, no connected graph maximizes fractional vertex cover reliability for every admissible pair of probabilities. Two interior parameter pairs force incompatible optimal shapes.

The graph order and size are fixed and all probabilities in the two tests are strictly positive. With three missing edges each test has a unique optimum up to isomorphism. The argument makes no general classification for other densities.

## Problem and status

David Brown, Caitlynn Clawson, Aysel Erey, Rudy Garcia, Carter Green, Derek Hein, Samuel Powell. Journal of Combinatorial Mathematics and Combinatorial Computing 122 (2024), 157–172. [Fractional Vertex Cover Reliability of Graphs, Conjecture 2 on p. 171](https://combinatorialpress.com/article/jcmcc/Volume%20122/fractional-vertex-cover-reliability-of-graphs.pdf#page=15). [DOI 10.61091/jcmcc122-13](https://doi.org/10.61091/jcmcc122-13).

**Disproved** · `unverified-novel`. Checked the parameter domain and the proposed lexicographic optimizer. Searches for fractional vertex cover reliability, uniform optimality and the authors found the original paper but no earlier refutation among the records examined. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Dense.lean) is the starting point for the formalization. The main results are `FRel.refute`, `FRel.impossible`, `FRel.lexLoses`, `FRel.alternatives`, `FRel.Five.counter`.

- [`Model.lean`](lean/Model.lean) Defines independent vertex assignments, cover probabilities and the simultaneous optimum.
- [`Initial.lean`](lean/Initial.lean) Shows the lexicographic graph loses at the first parameter pair.
- [`Answer.lean`](lean/Answer.lean) Rules out a common maximizer and compares the two shapes for three omissions.
- [`Dense.lean`](lean/Dense.lean) Assembles the parameter range and negates the conjecture.
- [`Five.lean`](lean/Five.lean) Checks a concrete pair of five-vertex graphs with seven edges.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/fractional-cover-reliability-dense-graphs
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
