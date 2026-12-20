# Source and scope

V. Gurvich, D. Martynov, V. Maximchuk, M. Vyalyi. INTEGERS 24 (2024), #G1. [Conjecture 1, p. 18](https://math.colgate.edu/~integers/yg1/yg1.pdf#page=18).

## Formal claim

The source quantifies over 0 < k < n. Each move removes one token from exactly k distinct nonempty piles. The lower weight bound and height bound hold generally, and the proof gives the replacement upper bound km + (k−1)m.

See `Slow.counterexamples`, `Slow.bounds` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Checked the journal statement and subsequent work on exact slow Nim. A companion study attains the same excluded endpoint for moves on nine piles. This proof gives a smaller counterexample and a general replacement upper bound. Citation access was incomplete.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
