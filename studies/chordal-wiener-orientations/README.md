# Strong orientations need not maximize the Wiener index of a chordal graph

Cones over squares of sufficiently long paths of even order are 2-connected chordal counterexamples. An explicit orientation beats every strong orientation.

The sum uses ordered pairs and assigns zero to unreachable pairs. For even n ≥ 10²⁰ the graph has n+1 vertices. Neither minimality of the example nor optimality of the displayed orientation is claimed.

## Problem and status

M. Knor, R. Škrekovski, A. Tepeh. Ars Mathematica Contemporanea 11 (2016), 327–352. [Conjecture 8.5, p. 343, restated as Conjecture 4.5 in the authors’ 2024 survey](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-IQX3HB6W/559c64df-25b6-4c59-861b-d26f0e4f8eb7/PDF#page=17). [DOI 10.26493/1855-3974.795.ebf](https://doi.org/10.26493/1855-3974.795.ebf).

**Disproved** · `unverified-novel`. Checked the two survey statements and searched for chordal graphs, strong orientations and maximum Wiener index. Results about grids and trees do not settle the chordal assertion. No prior disproof was identified in the sources searched. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md) and [proof guide](writeup/proof-guide.md). The [entry module](lean/Refutation.lean) is the starting point for the formalization. The main results are `Wiener.refute`, `Wiener.family`.

- [`Counting.lean`](lean/Counting.lean) Derives the strict upper bound for strong orientations from the shortcut estimates.
- [`Zigzag.lean`](lean/Zigzag.lean) Constructs an orientation meeting the contrasting lower bound.
- [`Refutation.lean`](lean/Refutation.lean) Proves the cone is 2-connected and chordal and compares the indices to refute the universal assertion.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/chordal-wiener-orientations
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
