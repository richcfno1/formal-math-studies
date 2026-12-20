# Proof guide for singleton three-rainbow domination of generalized Petersen graphs

Each column has six positions on each of the outer and inner layers. A minimum run forces its neighboring shifts. The key issue is whether short interruptions can absorb the mismatch at the end of a full turn. Sections 3–5 quantify this obstruction, while Section 6 treats the cycle too short for the general argument.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. The graph and its columns
2. Minimum columns and their neighbors
3. What a heavier column can change
4. Passing a short interval
5. A local excess theorem
6. The three-column case
7. Completing the bounds
8. Verification and scope

## Lean proof map

- [`Basis.lean`](../lean/Basis.lean) models the two cyclic strings of singleton labels and checks coverage color by color.
- [`Columns.lean`](../lean/Columns.lean) converts between vertex labels and a six-row column model while preserving weight.
- [`Long.lean`](../lean/Long.lean) controls how runs of compatible columns propagate around the twisted seam.
- [`Construction.lean`](../lean/Construction.lean) builds the upper-bound labelings, including a shorter construction for k = 3.
- [`Answer.lean`](../lean/Answer.lean) combines the bounds and extracts the five-column witness.
