# When do two layers suffice for competing patterns?

Give a copy of 132 weight one and a copy of 213 weight $t$, with $0<t\le1$. Both can occur in a permutation formed by concatenating decreasing blocks of increasing values. How many blocks are needed to achieve the limiting optimum?

Let $x_i$ be the layer proportions and let $V(t)$ be the largest value of

$$
F_t(x)=\sum_{i<j}x_ix_j(x_j+t x_i),\qquad x_i>0,\quad\sum_i x_i=1
$$

over all finite lists. The usual packing density has an extra factor of three.

- **Attainment and transition.** A finite maximizing list always exists. Two layers suffice exactly when $1-4t+4t^2-4t^3\le0$. The threshold is about $0.319448459736$. Below it a specific split of the best pair improves the value.
- **Size of the smallest optimizer.** With $s=\sqrt3$, the least length is $\log(1/t)/\log(1+s)+O(1)$ as $t$ decreases to zero. The error bound in [Asymptotic](lean/Asymptotic.lean) is explicit. At zero the supremum has no finite maximizer.
- **Value and stability.** Put $A=(2s-3)/3$ and $B=(7s-12)/3$. Then $t^2/4096\le V(t)-A-Bt\le t^2/(4A)$. A weighted sum of absolute departures from the geometric growth law is at most $t/A$ for every maximizing list.
- **Oriented graphs.** The same optimum and minimum support size hold for a mixture of out-stars and in-stars with independent weighted vertex draws. Nonadjacent vertices with positive mass in an optimizer must have identical neighbors on the support.
- **Finite counts.** For every $n\ge3$, binomial averaging produces integer layers with weighted density at least $3V(t)$. A complementary upper bound has factor $n^2/((n-1)(n-2))$.

The [technical notes](writeup/main.md) give the proof, quantifiers and relation to the ordinary permutation problem. The Lean development treats the Price polynomial, arbitrary finite weighted oriented graphs and integer lists of layer sizes. The usual permutation interpretation uses the layered reduction in [Bastos and Coregliano, Theorem 1.3](https://arxiv.org/pdf/1510.07312#page=3). The weighted symmetrization adapts [Huang, Lemma 2.1](https://arxiv.org/pdf/1303.3101#page=3). Priority for the two-weight results remains unverified.

## Reproduce

Run from the repository root.

```sh
python -B studies/layered-pattern-competition/scripts/check_small.py
python -B tools/verify_study.py studies/layered-pattern-competition
python -B tools/validate_repo.py --strict-clean
```

[Main](lean/Main.lean) imports every proof module. [Audit](lean/Audit.lean) inspects the model, principal claims and theorem dependencies. [Compiler and replay log](verification/verification.txt), [audit output](verification/audit.txt), [independent kernel check](verification/nanoda.json) and [hashes](verification/SHA256SUMS.txt) are included. The optional Python check compares 46,230 permutations with layered optima for six coefficients and enumerates all 729 orientations with possible missing edges on four labeled vertices at one fixed mass vector.
