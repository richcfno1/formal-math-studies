# Source and scope

L. Dvořáková, E. Pelantová, D. Opočenská, A. M. Shur. Theoretical Computer Science 922 (2022), 158–169. [Conjecture 25, p. 17 of the author version](https://arxiv.org/pdf/2112.02854#page=17). [DOI 10.1016/j.tcs.2022.04.021](https://doi.org/10.1016/j.tcs.2022.04.021).

## Formal claim

The minimum is attained. Every optimal word uses each letter in every suffix, and a finite factor attains the ratio using its least period. At d = 11 the formula gives 10/9.

See `Balance.answer`, `Balance.endpoint`, `Balance.full_endpoint` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the author version, the publisher abstract and follow-up work on minimal critical exponents and balanced sequences. The 2025 account cited in the note identifies the odd cases from 13 as outstanding. No general solution was found in the records reviewed.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
