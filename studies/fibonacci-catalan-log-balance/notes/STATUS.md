# Source and scope

K. Kowitz, F.-Z. Zhao. Journal of Integer Sequences 29 (2026), Article 26.5.8. [Conjecture 26, p. 20](https://cs.uwaterloo.ca/journals/JIS/VOL29/Kowitz/kowitz7.pdf#page=20).

## Formal claim

The first comparison uses indices 1, 2 and 3. The effective estimate for the scaled difference has error at most 100/n for n ≥ 50.

See `CF.explicit_statement`, `CF.uniform_limit`, `CF.effective` and the [printed statement and definitions](../verification/audit.txt).

## Literature check on 2026-12-19

Reviewed the source and OEIS A277220 search record and searched for the authors, the sequence identifier and log-balancedness. No earlier resolution surfaced in the indexed results. Unindexed work remains possible.

Lean verifies the formal claim. Matching its definitions to the source and assessing priority require separate review.
