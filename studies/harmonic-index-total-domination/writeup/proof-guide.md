# Proof guide for a sharp lower bound for the harmonic index of trees under total domination

The chosen set of marked vertices supplies an upper bound for the total domination number. The proof pays for those vertices from the harmonic sum, first controlling the contribution away from the root. Sections 5–6 account for the distinction between a second branch and several remaining paths. The star then determines the precise maximum error.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. The conjecture and two counterexamples
2. Choosing a total dominating set
3. Splitting the harmonic sum
4. Nonnegative contributions away from the root
5. When a second vertex branches
6. Counting vertices along the remaining paths
7. The maximum error and its limit
8. Formal verification and scope

## Lean proof map

- [`Mark.lean`](../lean/Mark.lean) builds a total dominating set recursively from the leaves.
- [`Global.lean`](../lean/Global.lean) combines local contributions with counting estimates at branch vertices.
- [`Correction.lean`](../lean/Correction.lean) proves the corrected inequality for all orders.
- [`Stars.lean`](../lean/Stars.lean) computes the extremal discrepancy exactly on stars.
- [`Answer.lean`](../lean/Answer.lean) refutes the original inequality and characterizes the uniform corrections.
