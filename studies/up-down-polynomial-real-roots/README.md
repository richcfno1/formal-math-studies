# Real roots of up-down polynomials with a single zero block

Indices of the form 10ᵈ1ʳ yield a real-rooted polynomial exactly for d ≤ 1 or for d = 2 and r ≥ 3. Infinitely many indices with two zeros give irrational real roots and refute both conjectures.

The classification concerns the binary words consisting of a leading one, d zeros and r final ones. Taking d = 2 and r ≥ 4 disproves both universal assertions, with 79 as a witness. Leading padding does not contribute to the count of zeros.

## Problem and status

Vladimir Shevelev. INTEGERS 12 (2012), A1. [The Number of Permutations with Prescribed Up-Down Structure as a Function of Two Variables, §11, items 1 and 2 on p. 33](https://math.colgate.edu/~integers/m1/m1.pdf#page=33).

**Disproved** · `unverified-novel`. Checked the journal statements and searched for rational and real roots of up-down and descent polynomials. Earlier work on integer roots and root moduli and the A203827 record did not provide an answer to these two claims. The search is incomplete. The [search record](notes/STATUS.md) is dated 2026-12-20. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Shevelev.lean) is the starting point for the formalization. The main results are `Up.conjecture_one`, `Up.conjecture_two`, `Up.index_classification`, `Up.simultaneous`, `Up.unbounded`.

- [`Signature.lean`](lean/Signature.lean) Encodes comparisons of adjacent permutation entries in binary.
- [`Counts.lean`](lean/Counts.lean) Derives the counting formula for the one-gap family.
- [`Splitting.lean`](lean/Splitting.lean) Characterizes when the family polynomial splits into real linear factors.
- [`Shevelev.lean`](lean/Shevelev.lean) Connects the roots to admissible indices and gives the two disproofs.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/up-down-polynomial-real-roots
```

The verifier treats Lean warnings as errors and replays all 13 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
