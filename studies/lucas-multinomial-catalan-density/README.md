# A power saving for nonintegral Lucas multinomial Catalan numbers

For each fixed positive order, Lucas multinomial Catalan numbers are integral on a set of natural density one. A power-saving bound applies to the exceptions for finitely many orders simultaneously.

The journal statement uses coprime nonzero integer parameters, nonzero terms at positive indices and nonzero discriminant. Density is taken on 1 ≤ n ≤ N. Infinitely many exceptions remain compatible with this result.

## Problem and status

J. Cera da Conceição. Journal of Integer Sequences 26 (2023), Article 23.9.7. [Conjecture 28, p. 25](https://cs.uwaterloo.ca/journals/JIS/VOL26/Cera/cera4.pdf#page=25).

**Proved** · `unverified-novel`. Reviewed the journal conjecture and its arXiv:2410.04857 version in the study record. Searches for Lucas multinomial Catalan numbers, density, integrality and Conjecture 28 found no prior full proof. The source’s cofiniteness result addresses a stronger property under different hypotheses. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/CeraResult.lean) is the starting point for the formalization. The main results are `Cera.conjecture28`, `Cera.simultaneous`, `Cera.power_saving`.

- [`CeraResult.lean`](lean/CeraResult.lean) Transfers sparse exceptional sets to integrality of the rational expression and proves the density limit.
- [`Exceptional.lean`](lean/Exceptional.lean) Quantifies the number of exceptional indices via prime-power ranks.
- [`Saving.lean`](lean/Saving.lean) Gives a power saving for simultaneous divisibility by a fixed generalized factorial.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. Set `MATHLIB_DIR` to a built Mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python tools/verify_study.py studies/lucas-multinomial-catalan-density
```

The verifier treats Lean warnings as errors and replays all 12 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
