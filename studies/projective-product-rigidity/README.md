# When Birkhoff contraction is multiplicative

**Proved in Lean 4.** For a product of strictly positive rectangular matrices with nonzero Birkhoff coefficients, the classical product bound is attained exactly when every neighboring pair attains its bound and every interior matrix has rank at most two. There is no rank restriction on the two outer matrices.

[Technical notes and proofs](writeup/main.md) · [Principal statements](lean/Main.lean) · [Definitions and axiom audit](lean/Audit.lean) · [Study metadata](metadata.json)

## Consequences

For $R(A)=\max_{i,j,k,l}A_{ik}A_{jl}/(A_{il}A_{jk})$, write $\tau(A)=(\sqrt{R(A)}-1)/(\sqrt{R(A)}+1)$. The classical bound is $\tau(A_1\cdots A_m)\le\prod_h\tau(A_h)$.

- **Powers.** If $\tau(A)>0$, equality at any exponent $m\ge3$ is equivalent to equality for the square together with $\operatorname{rank}(A)\le2$. It implies equality at every positive exponent. A three-by-three example shows why the square alone does not suffice.
- **Near equality.** The difference $\tau(A)\tau(B)-\tau(AB)$ controls both the error in rounding the normalized row and column data to common signs and the weight imbalance between the two resulting classes. A converse estimate holds as well. The constants depend only on the individual coefficients. The underlying moment inequality has two separately sharp terms.
- **Optimal diagonal weights.** Insert a nonzero nonnegative diagonal between each neighboring pair. The largest possible coefficient equals a finite maximum over paths of index pairs, with edge weights given by the coefficients of two-by-two submatrices. At most two positive entries per diagonal suffice. Requiring every diagonal entry to be positive preserves the supremum, which can fail to be attained. A separate criterion decides whether positive weights can attain the full product bound.

All index sets are finite and nonempty. If any coefficient vanishes, the product bound already forces equality. The diagonal optimization theorem includes this case. The stability and classification statements assume positive individual coefficients.

## Proof map

Every declaration below belongs to the `Projective` namespace.

| Mathematical step | Lean declarations |
| --- | --- |
| Cross ratios and exact coefficient | [`exists_exact`, `tau_exact`](lean/Coefficient.lean) |
| Two-factor bound and equality by a common sign partition | [`submultiplicative`, `product_equality`](lean/Contraction.lean) |
| Forced middle matrix and compatibility of two extremizing pairs | [`exact_triple_iff`](lean/Sandwich.lean), [`same_rows`](lean/RankTwo.lean), [`glue`](lean/Gluing.lean) |
| Local criterion and simultaneous description of all interior factors | [`triple_criterion`, `chain_criterion`](lean/Main.lean), [`constructive_local`](lean/Local.lean) |
| Moment identity, sharpness and reverse bound | [`loss_identity`, `dispersion_sharp`, `imbalance_sharp`](lean/Deficit.lean), [`loss_upper`](lean/Reverse.lean) |
| Dimension-independent stability and rounding | [`quantitative_product`](lean/Main.lean), [`inverse_estimate`, `energy_rounding`, `sign_imbalance`](lean/Stability.lean) |
| Powers, explicit entries and minimal example | [`power_criterion`](lean/Main.lean), [`power_entries`](lean/Powers.lean), [`square_only`, `small_dimension`](lean/Examples.lean) |
| Reduction to two intermediate indices and attainment for any selected pair | [`pair_reduction`](lean/Mixtures.lean), [`binary_optimum`](lean/Binary.lean), [`window_attained`](lean/Window.lean) |
| Dynamic program and positive approximation | [`path_optimum`](lean/Optimization.lean), [`positive_supremum`](lean/Supremum.lean), [`diagonal_optimization`](lean/Main.lean) |
| Attaining the full bound and failure of positive attainment | [`tune_iff`](lean/Scales.lean), [`tuning_test`](lean/Tuning.lean), [`unattained`](lean/Nonattainment.lean) |

## Source and scope

The [three research questions](writeup/main.md#1-three-questions-about-a-product) are formulated in this study. The background convention comes from [Cohen and Fausti, *Hyperbolic contractivity and the Hilbert metric on probability measures*, arXiv:2309.02413v2, Proposition 4.1, equation (25), p. 16](https://arxiv.org/pdf/2309.02413v2#page=16). For strictly positive matrices, their minimum cross ratio is the reciprocal of $R$. Their [Theorem 2.6](https://arxiv.org/pdf/2309.02413v2#page=6) treats hyperbolic contraction. [Jones (1997), p. 774](https://doi.org/10.1214/aoap/1034801253) records the product inequality. [Hilliard (1987)](https://doi.org/10.1137/0608058) treats a related equality problem for an eigenvalue bound in terms of the extreme matrix entries.

Lean starts with the finite cross-ratio formula. The metric interpretation, literature priority and operation count are outside the formal claims. The criterion for positive diagonal attainment addresses the full product bound. When the path optimum is strictly smaller, its positive attainment remains a separate problem.

The search through 2026-12-26 covered the repository catalog, concurrent study topics, public branches, arXiv, citation trails and searches targeting bibliographic indexes and formalization repositories. Some indexes restricted access. The search identified no equivalent local criterion or diagonal optimization theorem. Priority remains unverified. These Apache-2.0 technical notes and proofs were developed with ChatGPT and have no claim of peer review.

## Reproduction

Use Python 3.10 or newer and Lean 4.37.1. Set `MATHLIB_DIR` to a built checkout of Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. From the repository root run

```sh
python -B studies/projective-product-rigidity/scripts/check.py
python -B tools/verify_study.py studies/projective-product-rigidity
python -B tools/validate_repo.py --strict-clean
```

The [finite checks](scripts/check.py) use exact rational arithmetic. Among 512 positive three-by-three examples, 498 have positive coefficient. Of those, 44 attain the square bound and 8 attain the cube bound. The script also tests 5,000 moment inequalities and a four-factor diagonal optimization by exhaustive path search, a recurrence, explicit sparse weights and 200 trials with strictly positive diagonals. Its answers are independent of the Lean proof.

The [verification log](verification/verification.txt) covers compilation with warnings as errors and `leanchecker` replay of all 28 modules. The [audit output](verification/audit.txt) displays 46 definitions, 26 principal statements and axiom dependencies for all 155 theorems. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [checksums](verification/SHA256SUMS.txt) cover the study files.

The optional [independent check](scripts/replay.py) exported every audited theorem and its dependencies. Nanoda accepted all 22,812 declarations in the export. With `leanexport` and `nanoda_bin` on `PATH`, run the following in a clean checkout. The temporary build is needed until the export finishes.

```sh
study="$PWD/studies/projective-product-rigidity"
python -B tools/verify_study.py "$study" --keep-build
(cd "$MATHLIB_DIR" && lake env python -B "$study/scripts/replay.py")
```

Move the retained `$study/.build` outside the checkout before strict validation. The [Nanoda report](verification/nanoda.json) includes the theorem targets and hashes of the sources, checker binaries and temporary export.
