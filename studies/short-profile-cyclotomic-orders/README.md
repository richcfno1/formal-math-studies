# Cyclotomic orders for partitions with short profile steps

The third and ninth cyclotomic orders are determined for every part bound. Keith's proposed triple congruence holds exactly when the block index is divisible by three.

The polynomials include the empty partition, allow each occupied size once or twice and bound every drop, including the final drop to zero, by two. The ninth cyclotomic factor occurs exactly once for N congruent to 7 modulo 9, and is absent otherwise. The second clause of Conjecture 2 first fails at k = 1.

## Problem and status

William J. Keith. INTEGERS 20 (2020), A78. [A Note on Partitions with Short Profile Steps, Conjectures 1 and 2 on pp. 6–7](https://math.colgate.edu/~integers/u78/u78.pdf#page=7).

**Disproved-with-nuance** · `reproof`. Checked the journal statements and searched for Keith's profile-polynomial congruences. The earlier Lean development already addresses both conjectures and the correction. General generating-function questions in Keith's earlier work have different targets. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

- [wray-lee, oeis-conjectures-lean, Proofs/INT_20_A78.lean, commit a5c7084](https://github.com/wray-lee/oeis-conjectures-lean/blob/a5c708416aaf9d3e23eb014c5a456439040bf40c/Proofs/INT_20_A78.lean) This earlier Lean proof covers Conjecture 1, the first clause of Conjecture 2 and the same counterexample and correction for its second clause.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Keith.lean) is the starting point for the formalization. The main results are `Profile.conjecture_two`, `Profile.conjecture_one`, `Profile.corrected_two`, `Profile.both_orders`, `Profile.first_failure`.

- [`Partitions.lean`](lean/Partitions.lean) Builds the bounded partition model and proves its generating-polynomial recurrence.
- [`Parity.lean`](lean/Parity.lean) Reduces coefficient tests for divisibility to parity recurrences.
- [`Nine.lean`](lean/Nine.lean) Determines the ninth cyclotomic order and the corrected block congruence.
- [`Keith.lean`](lean/Keith.lean) Collects both conjectures and the exact orders in the integer polynomial ring.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/short-profile-cyclotomic-orders
```

The verifier treats Lean warnings as errors and replays all 11 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
