# Extremal values of absolute multiplicative persistence

Bijective absolute multiplicative persistence first reaches positive level a at a(a+1), uniquely in base a. The proof classifies near-record inputs and constructs bases giving the same prescribed height under ordinary and bijective numeration.

Each digit-product trajectory uses one fixed base. Bijective digits are 1 through b and allow unary notation, whereas ordinary digits run from 0 to b−1 with b ≥ 2. The minimum formula concerns positive levels and gives 110 at level ten, correcting the entry in Table 39.

## Problem and status

T. Lamont-Smith. Journal of Integer Sequences 24 (2021), Article 21.6.7. [Conjectures 7 and 8, p. 22, and the related Conjecture 2, p. 5](https://cs.uwaterloo.ca/journals/JIS/VOL24/Lamont/lamont5.pdf#page=22).

**Proved** · `unverified-novel`. Searched for Lamont-Smith, bijective numeration, absolute persistence and Conjecture 7 and reviewed the earlier OEIS A330152 comparison. Most results concern ordinary digits or fixed bases. Few direct matches surfaced and the accessible material contained no earlier proof of the principal minimum formula. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Envelope.lean) is the starting point for the formalization. The main results are `Lamont.conjecture7`, `Lamont.unique_base`, `Lamont.conjecture8`, `Lamont.conjecture2`, `Lamont.simultaneous`, `Lamont.three_points`.

- [`Bijective.lean`](lean/Bijective.lean) Constructs the unique bijective-base digit expansion.
- [`Envelope.lean`](lean/Envelope.lean) Establishes the first occurrence and the unique maximizing base for each positive level.
- [`Classical.lean`](lean/Classical.lean) Relates ordinary digit products to the simultaneous height construction.
- [`Records.lean`](lean/Records.lean) Identifies the three record-level inputs between consecutive records from level six onward.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/absolute-multiplicative-persistence
```

The verifier treats Lean warnings as errors and replays all 8 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
