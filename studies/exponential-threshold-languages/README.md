# Exponential growth of threshold languages on five or more letters

For every n ≥ 5 one positive integer D gives at least 2^⌊N/D⌋ distinct threshold words of each length N over n letters. The proof constructs an injection and recovers the choices from the word.

D may depend on the alphabet and is chosen before the length. The injection includes length zero. Each nonempty contiguous factor has exponent at most n/(n−1), computed with its least positive period.

## Problem and status

Pascal Ochem. RAIRO – Theoretical Informatics and Applications 40 (2006), 427–441. [Conjecture 4.4, p. 439](https://www.numdam.org/item/ITA_2006__40_3_427_0.pdf#page=13). [DOI 10.1051/ita:2006020](https://doi.org/10.1051/ita:2006020).

**Proved** · `unverified-novel`. Reviewed Ochem, Currie–Mol–Rampersad (JIS 2020, including n ≥ 27), Bui–Rosenfeld (MFCS 2025), Tunev and Climenhaga on growth and threshold words. Accounts of the number of remaining cases differ. No earlier proof covering the whole range was located in the material reviewed. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Growth.lean) is the starting point for the formalization. The main results are `Growth.ochem`, `Growth.journal`.

- [`Growth/Statement.lean`](lean/Growth/Statement.lean) States the growth property with one scale for every length.
- [`Growth/FiniteWords.lean`](lean/Growth/FiniteWords.lean) Connects finite words to factors and periods.
- [`Growth.lean`](lean/Growth.lean) Combines the range through 44 with the large-alphabet argument and exposes the full injection statement.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/exponential-threshold-languages
```

The verifier treats Lean warnings as errors and replays all 76 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

From this directory, run `python -B scripts/make_tables.py --check` to compare the generated files and `python -B scripts/check_codes.py` to check the 40 rows independently.
