# A smallest counterexample in Amalgamation Nim

The multiplicity vector ⟨3,3,5,1⟩ is losing and satisfies the proposed winning condition. It is the unique counterexample of minimum total size, with 28 coins in twelve heaps.

The four entries count heaps of sizes one through four at the start. All nonempty heaps can merge, including equal sizes, and later heaps can exceed size four. The 28-coin cutoff concerns the minimality classification only.

## Problem and status

S. C. Locke, B. Handley. INTEGERS 21 (2021), G2. [Amalgamation Nim, Conjecture 10 on p. 9 and rules on p. 2](https://doi.org/10.5281/zenodo.10842684).

**Disproved** · `unverified-novel`. Reviewed the citation record and searched for Locke–Handley and Conjecture 10. The LuminaBench three-heap periodicity result and the restricted-merger variant address different questions. No earlier refutation was located. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Minimum.lean) is the starting point for the formalization. The main results are `Amalgamation.conjecture10_false`, `Amalgamation.classify`, `Amalgamation.minimum`, `Amalgamation.counterexample`.

- [`Certificate.lean`](lean/Certificate.lean) Checks legal responses to every possible first move and transfers the table to losing positions.
- [`Minimum.lean`](lean/Minimum.lean) Proves the unique exception up to 28 coins and the lower bound on all counterexample sizes.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/amalgamation-nim-minimum
```

The verifier treats Lean warnings as errors and replays all 5 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
