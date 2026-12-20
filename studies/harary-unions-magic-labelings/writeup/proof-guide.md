# Proof guide for vertex-magic total labelings for unions of cubic Harary graphs

Begin with the edge-first and vertex-first conventions on copies of the complete graph of order four. Sections 2–4 verify that inserting three special components preserves both the label ranges and the required sums. Section 5 lifts the construction to the larger cubic graphs. The final count treats labels on named vertices.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. Two labeling conventions
2. Two families of copies
3. Inserting the three fixed components
4. Checking the insertion positions
5. Lifting to Harary graphs
6. Counting and the exceptional component
7. Scope and formal verification

## Lean proof map

- [`Harary.lean`](../lean/Harary.lean) defines the cycle and diametrical edges and the edge-first labeling condition.
- [`Lift.lean`](../lean/Lift.lean) lifts the component labels while preserving incidence sums and bijectivity.
- [`Complete.lean`](../lean/Complete.lean) assembles the constructions for the full Harary family.
- [`Answer.lean`](../lean/Answer.lean) classifies the admissible numbers of copies of K₄.
