# Height-fourteen counterexamples in Pyramid Nim

Deleting the top one or two rows of a height-fourteen pyramid gives Grundy value 10 in each case, contradicting both predictions of 12. The one-row example also violates the side-deletion formula.

At n = 14 and k = 6 both clauses of Conjecture 1 fail. The same apex deletion is the board M₁₄(13,13) of Conjecture 3. The odd-height Conjecture 2 and minimality of the example are outside the formal claim.

## Problem and status

Stephen J. Curran, Daniel Gray, Stephen C. Locke, Richard M. Low. INTEGERS 22 (2022), G2. [Pyramid Nim, Conjecture 1 on p. 12 and Conjecture 3 on p. 13](https://math.colgate.edu/~integers/wg2/wg2.pdf#page=12). [DOI 10.5281/zenodo.10999630](https://doi.org/10.5281/zenodo.10999630).

**Disproved** · `unverified-novel`. Checked the source and searched for Pyramid Nim with Grundy values and height-fourteen counterexamples. The study's citation checks returned no earlier solution, with several services unavailable or rate-limited. These searches cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Result.lean) is the starting point for the formalization. The main results are `Pyramid.refute1`, `Pyramid.refute3`, `Pyramid.witness_one`, `Pyramid.witness_two`, `Pyramid.move_code`, `Pyramid.all_layers`.

- [`Play.lean`](lean/Play.lean) Defines undominated directed paths, deletion moves and the minimum excluded value.
- [`Lines.lean`](lean/Lines.lean) Proves that legal paths correspond in both directions to runs of adjacent swaps in a boundary word.
- [`Certificate.lean`](lean/Certificate.lean) Combines the eleven class identities and checks the two witness memberships.
- [`Result.lean`](lean/Result.lean) Identifies both boards and uses their Grundy values to refute the two conjectures.

Each direction of each sweep is checked in three intervals of nine steps. [Stages.lean](lean/Stages.lean) proves that the intervals compose to the original sweep. [Class0.lean](lean/Class0.lean) through [Class10.lean](lean/Class10.lean) check each interval and the final class identity.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The verifier selects a single Lean thread. Allow at least 6 GiB of temporary disk space for intermediate masks and compiled modules. From the repository root run

```sh
python tools/verify_study.py studies/pyramid-nim-height-fourteen
```

The verifier treats Lean warnings as errors and replays all 24 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

[Scripts](scripts/) include the certificate loader and the independent enumeration code. The kernel checks the decoded certificate.
