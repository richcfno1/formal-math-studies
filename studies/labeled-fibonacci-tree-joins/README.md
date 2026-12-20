# Upper bounds and prefix order in labeled Fibonacci trees

The subtree order is a binary prefix order on the universal strip, where some pairs lack common upper bounds. The paper's own example has infinitely many minimal upper bounds and no least one.

The prefix description is restricted to the open strip 0 < a + bφ < φ³. The counterexamples distinguish absence of any common upper bound from failure of a least upper bound when common bounds do exist. Intervals between comparable trees are finite throughout the order.

## Problem and status

Stéphane Legendre. The Fibonacci Quarterly 53 (2015), 152–167. [Labeled Fibonacci Trees, §8, unnumbered conjecture on p. 166](https://www.fq.math.ca/Papers1/53-2/Legendre10222014.pdf#page=15).

**Disproved** · `unverified-novel`. Compared the labeling and subtree conventions in the journal version and preprint. Searches by author, labeled Fibonacci tree orders, joins and prefix representations located no previous disproof or replacement classification in the records checked. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Order.lean) is the starting point for the formalization. The main results are `FibTrees.journal`, `FibTrees.sub_prefix`, `FibTrees.intervals`, `FibTrees.printed_minima`, `FibTrees.printed_failure`, `FibTrees.conditional_failure`.

- [`Basis.lean`](lean/Basis.lean) Relates the node labeling rules to walks between parameter pairs.
- [`Binary.lean`](lean/Binary.lean) Identifies the strip with finite binary words and the subtree relation with prefix order.
- [`Order.lean`](lean/Order.lean) Establishes the partial order and the obstruction to universal joins.
- [`Correction.lean`](lean/Correction.lean) Describes all minimal common bounds in the printed example.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/labeled-fibonacci-tree-joins
```

The verifier treats Lean warnings as errors and replays all 10 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
