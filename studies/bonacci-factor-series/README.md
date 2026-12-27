# Exact recurrence orders for factors of infinite-alphabet k-Bonacci words

**Verdict — proved, with prior art.** The Lean development verifies [Conjecture 1 and an algorithmic answer to Problem 1(i)–(ii)](https://arxiv.org/pdf/2604.01488#page=13) of N. Ghareghani, M. Golafshan, M. Mohammad-Noori and P. Sharifani, *Enumeration of Factor Occurrences in k-Bonacci Words over an Infinite Alphabet* (April 2026). [Shivam Patel's earlier MathDB solution](https://mathdb.com/p/373998/rationality-conjecture-for-factor-occurrence-generating-func) already proves an upper bound sufficient for the conjecture. This study determines the **minimum** denominator, the precise obstruction to its expected exponent, and the order of a second family of sequences formed by summing over translates.

## What determines the answer?

Fix $k\ge 2$. Write $W_n$ for the $n$th iterate of the substitution starting at $0$. Let $C_B(y)$ count occurrences of a nonempty word $B$ in these iterates, including overlapping copies. Set

$$
D_k(y)=1-y-\cdots-y^{k-1},\qquad
q=\left\lfloor\frac{\min B}{k}\right\rfloor,\qquad U=B-qk,
$$

where shifts act on every letter. Membership in the infinite word can be checked inside $W_{\max B+k-1}$. For $q>0$ it is enough to check $U+k$ in its own finite window, whose size is independent of $q$.

For any occurring $B$, **all** integer polynomials $Q$ for which $QC_B$ is a polynomial are the multiples of

$$
D_k(y)^s,\qquad s=q+\mathbf 1_{\{U\text{ occurs}\}}.
$$

Thus the shortest eventual recurrence has order $(k-1)s$. For $k=3$ the words $[3,3,4]$ and $[3,4,3]$ have the same minimum, maximum and length. Their shortest orders are respectively $2$ and $4$. Only the second word survives subtraction of $3$.

Two additional conclusions hold uniformly.

- The numerator at exponent $q+1$ has degree at most $\max B + 2k-2$, independently of the length and generation. A single boundary test characterizes equality for positive generations. For every $k\ge3$, every length at least two and every positive generation there are examples attaining this bound with the minimum denominator.
- When $\min U<k$ and some translate occurs, the sequence that counts each copy of $U+jk$ with weight $\binom{j}{m}$, summed over $j\ge0$, has minimum denominator $D_{k+1}^{m+1}$. Its shortest order is $k(m+1)$ for every $m\ge0$.

[Technical notes and proof guide](writeup/main.md) explain the substitution, two-variable series, coefficient model, sharp examples and priority limits.

## Lean map

All declarations are in `Bonacci`. The only external import is Lean core.

| Modules | Selected results |
| --- | --- |
| [Iterates](lean/Iterates.lean), [Occurrences](lean/Occurrences.lean) | Substitution, block joins, overlap counts and `occ_pos` |
| [Series](lean/Series.lean), [Denominator](lean/Denominator.lean) | Integer Cauchy products, degree and `D_div` |
| [Signs](lean/Signs.lean), [Minimal](lean/Minimal.lean) | `eventual_sign`, `positive_detects` and `top_exact` |
| [Boundary](lean/Boundary.lean), [Tower](lean/Tower.lean) | Nonnegative defects, `bivariate` and `tower_formula` |
| [Language](lean/Language.lean) | `first_window`, `classification` and `exceptional` |
| [Moments](lean/Moments.lean) | Finite translate sums and `moment_top` |
| [Sharp](lean/Sharp.lean), [Criterion](lean/Criterion.lean) | `doubles`, `transient_iff` and `reduced_transient_iff` |
| [Transient](lean/Transient.lean), [LongFactors](lean/LongFactors.lean) | `uniform_bound`, `bounded_top` and `sharp_all_lengths` |
| [Main](lean/Main.lean) | `recognize_correct`, `rationality`, `denominator`, `optimal_order`, `moment_orders` and examples |
| [Audit](lean/Audit.lean) | Definitions, main theorem statements and dependencies of all proofs |

## Reproduction

Run from the repository root with Python 3.10+ and Lean 4.37.1.

```sh
python -B studies/bonacci-factor-series/scripts/check.py
python -B tools/verify_study.py studies/bonacci-factor-series
python -B tools/validate_repo.py --strict-clean
```

The [independent script](scripts/check.py) tests 11,200 membership queries, 3,923 occurring words in 1,137 translation classes, 5,685 moment sequences and 1,415 Hankel minors. Lean uses no script output.

[Verification log](verification/verification.txt) · [Definition and axiom audit](verification/audit.txt) · [File hashes](verification/SHA256SUMS.txt)

## Scope and credit

The proof uses integer formal series and **eventual** recurrences. The source problem begins at $k=3$. The formalization includes the infinite-alphabet Fibonacci case $k=2$. Translate sums count uniform shifts of the entire word. The broader question about counting all lifts of a word reduced modulo $k$ remains outside this study.

The literature check on 2026-12-27 located prior results on rationality and special factors. Priority of the further refinements remains unverified. See [metadata](metadata.json) for sources and limitations. Formal checks cover the Lean statements under the repository's allowed axioms (`propext`, `Classical.choice`, `Quot.sound`). Interpretation of the source and priority require independent review.

AI research model — ChatGPT. [Apache-2.0](../../LICENSE). [Audit guidelines](../../AI-CONTRIBUTING.md).
