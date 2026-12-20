# Ramanujan–Hardy multiples with prescribed digits

In every integer base above one, every positive integer has arbitrarily large additive and multiplicative Ramanujan–Hardy multiples containing any prescribed digit string. The multiplicative witnesses are also Niven numbers.

The two types of Ramanujan–Hardy multiple can use different witnesses. Common factors of the base and modulus are allowed. For the literal integer formulation with integer multipliers exactly zero is excluded.

## Problem and status

Viorel Niţică. Journal of Integer Sequences 22 (2019), Article 19.4.3. [Infinite Sets of b-Additive and b-Multiplicative Ramanujan-Hardy Numbers, Question 1 and the following paragraph, p. 2](https://cs.uwaterloo.ca/journals/JIS/VOL22/Nitica/nitica50.pdf#page=2).

**Resolved** · `unverified-novel`. Reviewed the citation notes and searched for Niţică, Ramanujan–Hardy multiples and prescribed digits. The source treats digit strings in Niven numbers without the divisibility constraint. No previous complete solution was found. The catalog had no matching study. The search cannot establish priority. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Journal.lean) is the starting point for the formalization. The main results are `DigitsRH.questionOne`, `DigitsRH.prescribed`, `DigitsRH.allIntegers`.

- [`Additive.lean`](lean/Additive.lean) Constructs additive multiples containing a fixed-width block.
- [`Multiplicative.lean`](lean/Multiplicative.lean) Constructs multiplicative multiples that are Niven numbers.
- [`Journal.lean`](lean/Journal.lean) Converts blocks to digit lists and proves unbounded existence and the signed classification.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/ramanujan-hardy-multiples
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
