# Sharp forcing exponents for even theta graphs and trees glued at marked vertices

**Verdict.** Resolved for the finite weighted problems below. The proofs cover every nonempty finite vertex set, with arbitrary symmetric edge weights in $[0,1]$, including loops. No lower bound on individual degrees is required.

## How close to random must a graph be?

An even theta graph consists of internally disjoint paths of lengths $2a_1,\ldots,2a_k$ between two vertices. Here $k\ge2$ and all $a_i\ge1$. Write $E=2\sum_i a_i$, $g=\min_{i<j}(a_i+a_j)$ and $N_g=\#\{i<j:a_i+a_j=g\}$. Its girth is $2g$.

Let $T$ be its homomorphism density, $p>0$ the mean edge weight of the host, and $D$ the maximum absolute discrepancy on rectangles, normalized by the square of the host order. Lean proves

$$
(D/p)^{2g}\le 4^g\log(T/p^E),
\qquad
p^{E-2g}D^{2g}\le 4^g(T-p^E).
$$

At each fixed $0<p<1$, a bound $D^q\le C(T-p^E)$ with a finite nonnegative constant independent of the host exists **exactly for $q\ge 2g$**. The threshold includes real exponents. If the host is regular, the best constant in the reverse direction is explicit.

$$
T-p^E\ \ge\ N_g\,p^{E-2g}(4D)^{2g}.
$$

For paths of lengths $2,4,4$ at density $1/2$, the threshold is six and the largest coefficient multiplying $(4D)^6$ is $1/8$. Both statements are compiled examples. The factor two from the two shortest cycles matters.

## More general results

* **Replicated trees.** Glue $r\ge2$ copies of an $e$-edge tree at two vertices distance $n\ge1$ apart. A log bound with factor $4^n/(r-1)$ controls $(D/p)^{2n}$. The exponent is optimal. Gluing at additional marks preserves the bound for the selected pair.
* **Two sharp entropy coefficients.** Write $d$ for the relative entropy of the stationary vertex law against uniform measure, $J$ for the analogous joint entropy divergence of the walk endpoints at time $n$, and $M$ for the two-mark density. The inequality $A d+B J\le\log(M/p^{er})$ holds for every positive-density host exactly when $B\le r-1$ and $A+2B\le r(e-1)+2(r-1)$.
* **Two different equalities.** Equality at the random benchmark forces constant weights. On regular hosts and at distance at least two, equality in the two-endpoint entropy bound at the corner of the coefficient region allows nonconstant kernels. All positive weights must coincide and every three positive corners of a rectangle must force the fourth. These conditions suffice.

See the [mathematical account](writeup/main.md) for the model, proofs, limitations and literature, and the [Lean proof guide](writeup/proof-guide.md) for module dependencies and checks.

## Source and scope

The starting question is [Conlon, Fox and Sudakov, *Hereditary quasirandomness without regularity*, Conjecture 4.1, p. 398](https://people.math.ethz.ch/~sudakovb/hereditary-quasirandomness.pdf#page=14). This study addresses the girth rate for the families above using finite homomorphism densities. The original paper uses labelled copies. The writeup explains the collision correction. No universal forcing claim is made. A [2026 counterexample](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026) addresses the unrestricted conjecture.

The two-block obstruction, theta positivity, tree entropy method and earlier quantitative theta estimates have prior art. See [metadata](metadata.json) for references. The study is AI-assisted, has no peer-review claim and makes no claim of priority.

## Proof map

| Question | Lean files | Main declarations in `Theta` |
|---|---|---|
| Which exponent works? | [Applications](lean/Applications.lean), [Optimal](lean/Optimal.lean) | `theta_cut`, `theta_linear`, `theta_threshold` |
| What is the optimal regular coefficient? | [Regular](lean/Regular.lean), [Optimal](lean/Optimal.lean), [Sharp](lean/Sharp.lean) | `regular_pairs`, `best_cut`, `best_operator`, `block_expansion` |
| What survives arbitrary extra marks? | [Marked](lean/Marked.lean), [Applications](lean/Applications.lean) | `marked_cut`, `marked_entropy` |
| Which entropy coefficients work? | [Tradeoff](lean/Tradeoff.lean) | `entropy_region` |
| What are the equality cases? | [Rigidity](lean/Rigidity.lean), [Main](lean/Main.lean) | `entropy_equality`, `theta_equality`, `spine_equality` |
| Does an operator estimate also hold? | [Operator](lean/Operator.lean), [Applications](lean/Applications.lean) | `spine_operator`, `theta_operator` |

## Reproduce

From the repository root with the [pinned toolchain and Mathlib](../../VERIFICATION.md) available, run

```sh
python -B studies/theta-forcing/scripts/check_small.py
python -B tools/verify_study.py studies/theta-forcing
python -B tools/validate_repo.py --strict-clean
```

The first command is an independent finite sanity check. Lean proofs use no external data. The [audit](verification/audit.txt) shows definitions, main types and dependencies. The [verification log](verification/verification.txt) records the kernel replay. The [Nanoda record](verification/nanoda.json) covers all 299 theorem targets, with 29,844 declarations including dependencies. All files are covered by the repository's Apache-2.0 license.
