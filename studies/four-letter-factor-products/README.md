# The repetition threshold for products of factors on four letters

For every i ≥ 2 the threshold for products of i factors over four letters is i + 1/2. A single explicit morphic word realizes all the upper bounds.

The factors may overlap, repeat or be reordered. Every interval in each concatenation is tested. A finite obstruction for two factors supplies the lower bound for all i.

## Problem and status

P. Fleischmann, P. Ochem, K. Reshadi. Theoretical Computer Science 791 (2019), 123–126. [Unnumbered conjecture at the end of Section 3, p. 7 of the authors’ manuscript](https://www.lirmm.fr/~ochem/morphisms/ipieces.pdf#page=7). [DOI 10.1016/j.tcs.2019.04.013](https://doi.org/10.1016/j.tcs.2019.04.013).

**Proved** · `unverified-novel`. Compared the author manuscript with arXiv:1809.01426 and journal metadata. The typeset text was unavailable for comparison. The two-factor lower bound goes back to Mousavi and Shallit. Searching the authors, factor products and the four-letter threshold revealed no earlier matching general upper bound. The [search record](notes/STATUS.md) is dated 2026-12-19. No priority is claimed.

## Proof map

Read the [technical note](writeup/main.md). The [entry module](lean/Products.lean) is the starting point for the formalization. The main results are `Products.journal`, `Products.simultaneous`.

- [`Products.lean`](lean/Products.lean) Decodes overlapping windows in a 76-uniform image of a seven-letter fixed point and certifies the matching lower bound by finite pruning.
- [`Audit.lean`](lean/Audit.lean) Displays the product, period, admissibility and exact threshold predicates and audits both the separate and simultaneous assertions.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain) and Python 3.10 or later. From the repository root run

```sh
python tools/verify_study.py studies/four-letter-factor-products
```

The verifier treats Lean warnings as errors and replays all 15 proof modules with `leanchecker`. [Audit.lean](lean/Audit.lean) prints key definitions and checks the main results. It also inspects the dependencies of every local declaration, including private and generated declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Build and replay log](verification/verification.txt) · [Audit output](verification/audit.txt) · [SHA-256 manifest](verification/SHA256SUMS.txt)

The [auxiliary scripts](scripts/) document computations used in the study. The formal result can be checked without running the exploratory code.
