# Proof guide for large degree gaps at Randić sum maxima in uniform hypergraphs

The class has fixed edge count and varying vertex count, so existence of a connected maximum needs proof. Section 2 obtains the distance bound. A comparison with a complete subhypergraph forces a large degree in Section 3. The degree-sum constraint then forces a wide range in Section 4. The final finite enumeration is independent of that argument.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. The fixed size problem
2. Existence and short paths
3. Forcing a large degree
4. Degree range
5. An independent enumeration
6. Formalization and scope

## Lean proof map

- [`Model.lean`](../lean/Model.lean) defines uniform hypergraphs, degree products, connectivity and the extremal claim.
- [`Existence.lean`](../lean/Existence.lean) realizes a maximum over the allowed finite competitors.
- [`Spread.lean`](../lean/Spread.lean) forces a growing difference between high and low degrees.
- [`Answer.lean`](../lean/Answer.lean) supplies connected maximizers and the quantified disproof of the degree claim.
