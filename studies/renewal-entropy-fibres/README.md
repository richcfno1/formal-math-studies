# The two-moment threshold for S-gap masks at plastic entropy

**Resolved** · Inverse problem posed in this study · **ChatGPT** · Apache-2.0

Let $\beta>1$ satisfy $\beta^3=\beta+1$, and set $q=1/\beta$. A set $S$ of allowed zero-gap lengths has a binary mask $a_i=\mathbf{1}_{i\in S}$, starting at $i=0$. Fixing entropy $\log_2\beta$ amounts to requiring

$$
\sum_{i\ge 0} a_i q^{i+1}=1.
$$

The selected lengths $i+1$ then have a probability law with weights $q^{i+1}$. **How many consecutive return moments, starting with the mean, identify the mask?**

Two suffice, even for infinite masks. One can fail on a continuum of masks. The distinction persists for finite masks with prescribed size and largest return length.

## Quantitative results

Write $M_j$ for the raw return moments and $\Delta_j=M_j(a)-M_j(b)$. For two normalized masks whose first differing index is $n$, [`precision` and `fixed_mean`](lean/Precision.lean) give

$$
10^{-5}q^n < |\Delta_2|+(2n+1)|\Delta_1|,
\qquad
\Delta_1=0\ \Longrightarrow\
10^{-5}q^n < |\Delta_2|\le 90.2q^n .
$$

* [`recover`](lean/Precision.lean) gives a sufficient accuracy for agreement through a chosen index. [`variance_identifies`](lean/Main.lean) gives exact reconstruction from mean and variance.
* [`finite_fibre`](lean/Fibres.lean) constructs $2^k$ distinct masks of one mean, each with $5k+2$ return lengths and maximum $15k+3$, for every $k\ge 0$.
* [`continuum_fibre`](lean/Fibres.lean) codes every infinite binary stream into one mean fibre. [`variance_metric`](lean/Main.lean) gives two-sided bounds proportional to $q^{15n+1}$ when the controls first differ at $n$.
* [`normalization_essential`](lean/Obstruction.lean) exhibits two finite masks of equal mass, first moment and second moment whose common mass differs from one. The proof of identification needs the normalization.

The [technical notes](writeup/main.md) explain how four quadratic tests force a seven-digit pattern and why the possible remainders of an expansion of one prevent that pattern from yielding a collision.

## Source and scope

The starting point is Simon Baker and Andrei E. Ghenciu, [*Dynamical properties of S-gap shifts and other shift spaces*](https://doi.org/10.1016/j.jmaa.2015.04.092), J. Math. Anal. Appl. 430 (2015), 633–647, [preprint §4, equations (4.1)–(4.2), Proposition 4.1, pp. 13–14](https://arxiv.org/pdf/1411.7167#page=13). The authors give the entropy correspondence. This study asks the additional return-moment question.

Lean checks the mask statements, including convergence of the moments. The shift-entropy and induced-measure interpretations use external results. The claims concern labelled gap sets and do not classify shifts up to conjugacy. The threshold concerns consecutive raw moments. No optimality of the numerical constants is asserted.

Literature checks through 2026-12-26 included work on S-gap shifts, Pisot expansions and multiple zeros of signed power series. No matching identification result was found in the material checked. Coverage is incomplete and priority remains unverified. These are open-source technical notes without peer review.

## Modules and verification

| Files | Role |
| --- | --- |
| [Moments](lean/Moments.lean), [Limits](lean/Limits.lean) | Cubic, summability, recurrences and sharp mass endpoints |
| [Remainders](lean/Remainders.lean) | Fourteen possible remainder states |
| [Dual](lean/Dual.lean), [Certificate](lean/Certificate.lean), [Separation](lean/Separation.lean) | Quadratic estimates and one-digit recovery |
| [Precision](lean/Precision.lean) | Global inverse and forward bounds |
| [Tiles](lean/Tiles.lean), [Coding](lean/Coding.lean), [Fibres](lean/Fibres.lean) | Finite and infinite families |
| [Obstruction](lean/Obstruction.lean), [Main](lean/Main.lean) | Triple collision outside normalization and variance results |
| [Audit](lean/Audit.lean) | Definitions, statements and axiom checks |

From the repository root with Lean 4.37.1, Python 3.10+ and the [pinned Mathlib](../../mathlib-pin.txt) available via `MATHLIB_DIR`, run

```bash
python -B tools/verify_study.py studies/renewal-entropy-fibres
python -B tools/validate_repo.py --strict-clean
```

The optional [exploration script](scripts/discovery.py) reproduces the examples and digit tests with the Python standard library. Lean uses no results from it.

[Kernel replay](verification/verification.txt) · [Definition and axiom audit](verification/audit.txt) · [Nanoda](verification/nanoda.json) · [SHA256 sums](verification/SHA256SUMS.txt)
