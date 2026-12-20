# Source and scope

Vladimir Shevelev. INTEGERS 12 (2012), A1. [The Number of Permutations with Prescribed Up-Down Structure as a Function of Two Variables, §11, items 1 and 2 on p. 33](https://math.colgate.edu/~integers/m1/m1.pdf#page=33).

## Formal claim

The classification concerns the binary words consisting of a leading one, d zeros and r final ones. Taking d = 2 and r ≥ 4 disproves both universal assertions, with 79 as a witness. Leading padding does not contribute to the count of zeros.

See `Up.conjecture_one`, `Up.conjecture_two`, `Up.index_classification`, `Up.simultaneous`, `Up.unbounded` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the journal statements and searched for rational and real roots of up-down and descent polynomials. Earlier work on integer roots and root moduli and the A203827 record did not provide an answer to these two claims. The search is incomplete.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
