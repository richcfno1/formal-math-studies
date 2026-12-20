# Proof guide for dense counterexamples for fractional vertex cover reliability

The first parameter pair forces the missing edges to share an endpoint. The independent-set comparison at the second parameter pair forces a triangle of missing edges. These requirements are incompatible once at least three edges are omitted. Section 5 supplies a five-vertex example at simpler rational probabilities.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. Reliability and the conjecture
2. What the two points detect
3. Counting independent sets
4. Incompatible optimizers
5. A five-vertex calculation
6. Formal verification and scope

## Lean proof map

- [`Model.lean`](../lean/Model.lean) defines independent vertex assignments, cover probabilities and the simultaneous optimum.
- [`Initial.lean`](../lean/Initial.lean) shows the lexicographic graph loses at the first parameter pair.
- [`Answer.lean`](../lean/Answer.lean) rules out a common maximizer and compares the two shapes for three omissions.
- [`Dense.lean`](../lean/Dense.lean) assembles the parameter range and negates the conjecture.
- [`Five.lean`](../lean/Five.lean) checks a concrete pair of five-vertex graphs with seven edges.
