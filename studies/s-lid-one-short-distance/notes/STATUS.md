# Source and scope

Guilherme Zeus Dantas e Moura, Andrew Keisling, Astrid Lilly, Annika Mauro, Steven J. Miller, Matthew Phang, Santiago Velazquez Iannuzzelli. The Fibonacci Quarterly 61 (2023), 257–274. [Recurrence Relations for S-Legal Index Difference Sequences, Conjecture 2.8 on p. 265](https://fq.math.ca/Papers/61-3/miller01102023.pdf#page=9).

## Formal claim

For S = [1,k] minus {k − 1}, the identity a(n+1) = a(n) + a(n−k) holds for n ≥ k + 1. Uniqueness applies to the normal form allowing only the exceptional pair {1,k} at short distance. General legal representations need not be unique.

See `Lid.journal`, `Lid.normal_form`, `Lid.explicit_terms`, `Lid.recurrence` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked Conjecture 2.8, Proposition 2.3 and Example 3.11. The paper treats k = 2 and supplies the large-k result from k = 11. Searches by S-LID, forbidden distance and conjecture number found no earlier proof over the full parameter range.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
