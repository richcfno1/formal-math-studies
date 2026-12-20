# A lower bound for the generalized repetition threshold of ternary words

The proposed value 1 + 1/ℓ fails for every minimum period ℓ ≥ 10⁷. A finite prefix already forces a repetition exceeding a strictly larger bound.

The comparison permits any period at least ℓ, including nonminimal periods. The first 27000ℓ letters suffice. The proof leaves the smallest failing ℓ and the exact replacement threshold open.

## Problem and status

L. Ilie, P. Ochem, J. Shallit. Theoretical Computer Science 345 (2005), 359–369. [Conjecture 2, p. 7 of the authors’ manuscript](https://www.lirmm.fr/~ochem/morphisms/IOS-TCS.pdf#page=7). [DOI 10.1016/j.tcs.2005.07.016](https://doi.org/10.1016/j.tcs.2005.07.016).

**Disproved** · `unverified-novel`. The statement was checked in the authors’ public manuscript. Publisher pagination was unavailable for comparison. Reviewed the recorded citation search and searched for generalized ternary thresholds, Ilie, Ochem and Shallit. The bounds of Fiorenzi, Ochem and Vaslet and of Rumyantsev leave the proposed exact formula undecided. No previous refutation surfaced. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Ternary.lean) is the starting point for the formalization. The main results are `Ternary.refutation`, `Ternary.failure`, `Ternary.journal`.

- [`Ternary.lean`](lean/Ternary.lean) Counts digrams and forces a forbidden trigram match, converts it to a repetition and refutes the proposed threshold.
- [`Audit.lean`](lean/Audit.lean) Displays the repetition and threshold definitions, then checks the lower bound and the negated universal conjecture.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/ternary-generalized-threshold
```

The verifier treats Lean warnings as errors and replays all 6 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)
