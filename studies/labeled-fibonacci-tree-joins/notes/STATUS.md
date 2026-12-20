# Source and scope

Stéphane Legendre. The Fibonacci Quarterly 53 (2015), 152–167. [Labeled Fibonacci Trees, §8, unnumbered conjecture on p. 166](https://www.fq.math.ca/Papers1/53-2/Legendre10222014.pdf#page=15).

## Formal claim

The prefix description is restricted to the open strip 0 < a + bφ < φ³. The counterexamples distinguish absence of any common upper bound from failure of a least upper bound when common bounds do exist. Intervals between comparable trees are finite throughout the order.

See `FibTrees.journal`, `FibTrees.sub_prefix`, `FibTrees.intervals`, `FibTrees.printed_minima`, `FibTrees.printed_failure`, `FibTrees.conditional_failure` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Compared the labeling and subtree conventions in the journal version and preprint. Searches by author, labeled Fibonacci tree orders, joins and prefix representations located no previous disproof or replacement classification in the records checked.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
