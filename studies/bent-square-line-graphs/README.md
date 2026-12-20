# Bent strings of squares in line graphs of directed graphs

A 17-vertex graph satisfies the proposed attachment conditions yet has a proper nonrepresentable induced subgraph. Exactly one 12-vertex set induces a minimal obstruction.

A forbidden subgraph is minimal with respect to induced subgraphs. Representation uses a bijection to the arcs of an orientation of a finite simple graph. The disproof targets minimality and is consistent with the nonrepresentability conclusion of Proposition 5.3.

## Problem and status

V. Sivaraman, D. Slilaty. Journal of Combinatorial Mathematics and Combinatorial Computing 130 (2026), 19–32. [Unnumbered conjecture following Proposition 5.3, p. 28](https://doi.org/10.61091/jcmcc130-02).

**Disproved** · `unverified-novel`. Searched for Sivaraman and Slilaty, the title, strings of quadrilaterals and the conjecture after Proposition 5.3. The straight case in Proposition 5.4 leaves the bent case open. The direct indexed hits were sparse and showed no earlier counterexample. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Witness.lean) is the starting point for the formalization. The main results are `Squares.counterexample`, `Squares.restricted_false`, `Squares.classification`, `Squares.Example.unique`, `Squares.Example.minimal`.

- [`Digraphs.lean`](lean/Digraphs.lean) Encodes line graph representation and minimal failure under induced embeddings.
- [`Source.lean`](lean/Source.lean) Defines the string of squares and the two prescribed end attachments.
- [`Witness.lean`](lean/Witness.lean) Constructs the bent string and proves the conjectured minimality fails.
- [`Minimal.lean`](lean/Minimal.lean) Characterizes the induced obstructions inside the explicit example.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/bent-square-line-graphs
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
