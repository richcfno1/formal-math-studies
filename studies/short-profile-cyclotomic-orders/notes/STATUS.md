# Source and scope

William J. Keith. INTEGERS 20 (2020), A78. [A Note on Partitions with Short Profile Steps, Conjectures 1 and 2 on pp. 6–7](https://math.colgate.edu/~integers/u78/u78.pdf#page=7).

## Formal claim

The polynomials include the empty partition, allow each occupied size once or twice and bound every drop, including the final drop to zero, by two. The ninth cyclotomic factor occurs exactly once for N congruent to 7 modulo 9, and is absent otherwise. The second clause of Conjecture 2 first fails at k = 1.

See `Profile.conjecture_two`, `Profile.conjecture_one`, `Profile.corrected_two`, `Profile.both_orders`, `Profile.first_failure` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-20

Checked the journal statements and searched for Keith's profile-polynomial congruences. The earlier Lean development already addresses both conjectures and the correction. General generating-function questions in Keith's earlier work have different targets.

- [wray-lee, oeis-conjectures-lean, Proofs/INT_20_A78.lean, commit a5c7084](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/INT_20_A78.lean) This earlier Lean proof covers Conjecture 1, the first clause of Conjecture 2 and the same counterexample and correction for its second clause.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
