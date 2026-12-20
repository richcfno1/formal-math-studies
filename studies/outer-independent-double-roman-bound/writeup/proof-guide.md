# Proof guide for a sharp bound for outer-independent double Roman domination

A weighted cover is used to build two feasible labelings of the same graph. Bounding their combined weight controls the cheaper of the two. Section 5 compares the cycle rank with the number of simple cycles. Section 6 gives the family that attains both inequalities.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. Definitions and the source statement
2. A weighted vertex cover
3. Grouping leaves with their neighbors
4. The combined weight of the two labelings
5. Cycle counts and the exceptional orders
6. Equality at every positive cycle count
7. Formalization and verification

## Lean proof map

- [`Definition.lean`](../lean/Definition.lean) defines the four labels, the minimum weight, undirected simple cycles and cacti.
- [`Cover.lean`](../lean/Cover.lean) proves the weighted vertex-cover estimate used in the labeling construction.
- [`Spanning.lean`](../lean/Spanning.lean) derives the connected-graph bound and compares cycle rank to the count of simple cycles.
- [`Exact.lean`](../lean/Exact.lean) separates the two small exceptions from the complete positive result.
- [`Answer.lean`](../lean/Answer.lean) verifies the family attaining the bound.
