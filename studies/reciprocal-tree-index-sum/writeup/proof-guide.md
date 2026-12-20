# Proof guide for a sharp counterexample to Gao’s conjecture on reciprocal indices of trees

First check that the same positive symmetric function meets the two opposing extremal hypotheses at every order. Sections 2–3 perform those checks separately for the path and the star. Section 4 bounds the excess of their combined index, and Section 5 shows that double stars approach the bound without attaining it.

## Reading order

The [technical note](main.md) includes the full argument and its examples. The sections below follow its numbering.

1. The proposed implication
2. The two path bounds
3. The two star bounds
4. A uniform bound on the excess
5. Sharpness and infinitely many counterexamples
6. Formal verification and scope

## Lean proof map

- [`Definition.lean`](../lean/Definition.lean) defines edge sums and both the fixed-order and uniform formulations.
- [`Point.lean`](../lean/Point.lean) verifies the admissible symmetric weight and strict monotonicity.
- [`Bounds.lean`](../lean/Bounds.lean) proves the separate extrema and bounds the excess over the star.
- [`Gap.lean`](../lean/Gap.lean) approaches the limiting excess along double stars.
- [`Answer.lean`](../lean/Answer.lean) gives the fixed-order and global disproofs and the sharp constant.
