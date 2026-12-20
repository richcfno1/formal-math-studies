# Source and scope

Feng-Zhen Zhao. INTEGERS 25 (2025), A100. [The Log-Behavior of Some Sequences Related to a Linear Recurrence Sequence, equation (1) on p. 1 and Conjecture 1 on p. 8](https://math.colgate.edu/~integers/z100/z100.pdf#page=8).

## Formal claim

Forward differences use Δf(i)=f(i+1)−f(i), with A₀=A₁=1. The bound for general orders is sufficient and makes no claim of optimality beyond order four.

See `Zhao.conjecture_one`, `Zhao.classification`, `Zhao.sharp`, `Zhao.all_orders` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the journal conjecture and the LuminaBench solution record. Its fourth-order statement includes the optimal index. This proof uses signed trigonometric moments and gives a common estimate for all orders. No priority claim is made.

- [LuminaBench, Log-convex fourth differences of the meander numbers (2 December 2026)](https://github.com/LuminaBench/solved-conjectures/tree/main/solves/fourth-difference-log-convexity) Prior Lean proof and sharp starting point for fourth differences.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
