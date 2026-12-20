# Proof guide for the triplet Sombor maximum for triangle-free graphs

The triangle-free hypothesis gives every connected triple a unique center. Sections 2–3 optimize an edge contribution while retaining the equality conditions. Section 4 sums over centers and edges. The equality constraints in Section 5 recover the balanced complete bipartite graph up to isomorphism.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. A degree sum bound
2. Comparing the two radicals
3. An inequality for one edge
4. From triples to edges
5. The extremal graph
6. Independent computation
7. Formal verification

## Lean proof map

- [`Triples.lean`](../lean/Triples.lean) defines the index directly on connected induced triples.
- [`Wedge.lean`](../lean/Wedge.lean) shows that counting triples by their centers preserves the sum.
- [`Bound.lean`](../lean/Bound.lean) proves the refined inequality under an edge degree-sum cap.
- [`Answer.lean`](../lean/Answer.lean) specializes the result to the connected graph conjecture.
- [`Canonical.lean`](../lean/Canonical.lean) identifies equality by isomorphism to the balanced complete bipartite graph.
