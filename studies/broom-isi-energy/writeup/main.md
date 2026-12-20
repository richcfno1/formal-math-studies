# A counterexample to ISI energy monotonicity for broom-like graphs

> Technical note for the Lean formalization. The main statement is [`ISI.counterexample`](../lean/Counterexample.lean). This study has not undergone journal peer review.

**Result.** A conjecture of Jamal, Chbili and Imran predicts that moving a leaf into the handle of each broom increases inverse sum indeg energy. We give a counterexample on 35 vertices. Decomposing both matrices by the symmetries of a five-vertex clique reduces the comparison to four polynomials of degrees three and four. Exact rational intervals certify an energy loss of at least 0.227.

## 1   The conjecture

Form $B(q,a,t)$ by identifying each vertex of $K_q$ with one endpoint of its own path on $t$ vertices. Attach $a$ leaves at the other endpoint, which coincides with the first when $t=1$. Write $E(q,a,t)$ for the inverse sum indeg (ISI) energy defined in Section 2.

For fixed $q\geq3$, $a\geq2$ and $t\geq1$, Conjecture 1 of [1] asserts that

$$k\longmapsto E(q,a-k,t+k)\qquad(1\leq k<a)$$

increases with $k$. The upper limit retains at least one leaf per arm. The order $q(a+t)$ stays constant throughout the comparison.

**Theorem.** For $(q,a,t)=(5,6,1)$ the step from $k=1$ to $k=2$ gives

$$E(5,5,2)-E(5,4,3)\geq\frac{227}{1000}.\qquad (1)$$

In both graphs each arm starts at a vertex of the clique. The new handle has one more vertex and there is one fewer leaf per arm.

## 2   Decomposition by the clique

For an edge $xy$ with endpoint degrees $d_x,d_y$, put $M_{xy}=d_xd_y/(d_x+d_y)$. Set every other entry to zero. This real symmetric matrix has ISI energy

$$E=\sum_{j=1}^{35}|\lambda_j(M)|,$$

where each eigenvalue occurs according to its algebraic multiplicity. For both witnesses the vertices are pairs $(i,r)$ with $0\leq i<5$ and $0\leq r<7$. Distinct arms are joined only at their roots, the vertices with $r=0$. In a single arm the positions $r<s$ are adjacent precisely when $r+1=\min(s,t)$.

**Edge weights.** Every root has degree five, so each clique edge has weight $5/2$. In the first graph the terminal vertex has degree six. The root edge weighs $30/11$ and each pendant edge weighs $6/7$. In the second graph the three path degrees are $5,2,5$. Both path edges weigh $10/7$ and each pendant edge weighs $5/6$.

Let $D_t$ be the seven by seven matrix of one arm with clique edges omitted, using the weights just computed in the whole graph. If $e_0$ selects the root, define

$$L_t(c)=D_t+c e_0e_0^{\mathrm{T}}.\qquad (2)$$

The weighted clique matrix is $(5/2)(J-I)$, where $J$ is the all-ones matrix. The constant vector has eigenvalue $c=10$. Four mutually orthogonal vectors have $c=-5/2$. For $j=1,\ldots,4$ take $j$ initial ones followed by $-j$ and then zeros. Each has sum zero and is supported on a constant part of each later vector.

For such a clique eigenvector $u$, the function $f(i,r)=u_i v_r$ satisfies

$$(Mf)(i,r)=u_i(L_t(c)v)_r.\qquad (3)$$

Indeed only the root receives an additional contribution from the clique, namely $c u_i v_0$. Thus we need a basis for each of the two local matrices (2).

## 3   Local eigenvectors and multiplicities

Within the $7-t$ leaf positions take the same successive contrasts as in Section 2, extended by zero elsewhere. They are mutually orthogonal and give $6-t$ zero eigenvalues. At the terminal vertex the leaf contributions cancel, and every other row sees only zeros.

**Two path vertices.** Write $p=30/11$ and $b=6/7$. For every nonzero root of

$$P_c(x)=(x^2-5b^2)(x-c)-p^2x,\qquad (4)$$

an eigenvector of $L_2(c)$ has root and terminal entries $px,x(x-c)$ and common leaf entry $b(x-c)$. The root and leaf equations hold identically. The terminal equation is $p^2x+5b^2(x-c)=x^2(x-c)$.

**Three path vertices.** Put $r=10/7$, $s=5/6$ and $h=x(x-c)-r^2$. For every nonzero root of

$$Q_c(x)=(x^2-4s^2)h-r^2x(x-c),\qquad (5)$$

use path entries $r^2x,rx(x-c),xh$ and leaf entry $sh$. The terminal equation reduces to (5). At the internal vertex the sum is $rx(r^2+h)=rx^2(x-c)$. The two remaining types of rows follow by multiplication.

**Completeness.** Section 4 locates three distinct nonzero roots of (4) and four of (5) for each $c$. Their vectors are nonzero by the root entry. Symmetry gives orthogonality for distinct eigenvalues. Together with the leaf contrasts this supplies seven local vectors. By (3) and orthogonality on the clique, the five resulting groups form an orthogonal eigenbasis of order 35. The characteristic polynomials are therefore

$$x^{20}P_{10}(x)P_{-5/2}(x)^4,\qquad x^{15}Q_{10}(x)Q_{-5/2}(x)^4.$$

## 4   An exact comparison

Each integer $z$ in the table specifies the interval $[z/1000,(z+1)/1000]$. For each factor the last column bounds the sum of the absolute values of its roots, taken once. All decimal endpoints denote exact rational numbers.

| Factor | Integer starts $z$ | Absolute sum |
|---|---|---|
| $P_{10}$ | $-2245,1527,10716$ | $[14.487,14.490]$ |
| $P_{-5/2}$ | $-4512,-740,2751$ | $[8.001,8.004]$ |
| $Q_{10}$ | $-2233,-117,2144,10204$ | $[14.696,14.700]$ |
| $Q_{-5/2}$ | $-3318,-1877,396,2298$ | $[7.887,7.891]$ |

**Checking the intervals.** For each listed pair of a factor $F$ and a start $z$, direct substitution in (4) or (5) gives

$$F(z/1000)F((z+1)/1000)<0.$$

This finite sign test uses rational arithmetic. The intervals within each row are disjoint and avoid zero. Continuity gives a root in each. Their number equals the degree, so all are simple. To obtain the last column, add the endpoints in order for each positive interval and in reverse order with signs changed for each negative one.

The constant clique vector contributes one copy of the first row for the first graph and one copy of the third for the second graph. The remaining clique vectors contribute four copies of the second and fourth rows respectively. Hence

$$46.491\leq E(5,5,2)\leq46.506,$$

$$46.244\leq E(5,4,3)\leq46.264.$$

Subtracting the second upper bound from the first lower bound proves (1). The constant mode gains at most 0.213, while the other four modes together lose at least 0.440. Their multiplicity reverses the predicted order.

## 5   Scope and verification

Both tested indices are positive and consecutive. Both graphs still have at least four leaves per arm. Thus the example refutes even a nondecreasing interpretation of the conjecture and avoids any convention at the ends of its range.

The display after Conjecture 1 in [1] keeps $a$ fixed while increasing $t$. That comparison increases the order of the graph. Our result concerns the simultaneous changes in the numbered conjecture. It leaves the fixed-leaf comparison undecided.

**Formal proof.** The Lean 4 development defines the matrix from the adjacency relation in Section 2. It counts neighbors, constructs the clique and leaf contrasts, and verifies each eigenvector equation entry by entry. The sign tests use normalized rational expressions and the intermediate value theorem over the reals.

Energy in the formal statement is the sum of absolute values over the multiset of real roots of the characteristic polynomial. Given an orthogonal system of nonzero eigenvectors, we construct a left inverse of their column matrix by dividing each transposed column by its squared norm. This proves similarity to the diagonal matrix. The theorem `ISI.multiplicities` checks that each real root multiset has cardinality 35.

`ISI.counterexample` negates weak monotonicity. The strict version follows from the same witness.

**Independent computation.** The script [`example.py`](../scripts/example.py) constructs both rational matrices from edge lists. It evaluates each full determinant by fraction-free elimination at the 36 integers from $-17$ through $18$. Equality there proves the two polynomial identities of Section 3 by degree. It also checks all interval bounds.

A search through December 19, 2026 found no prior resolution of [1, Conjecture 1]. Priority remains uncertain.

### References

[1] F. Jamal, N. Chbili and M. Imran. Inverse Sum Indeg Spectrum of q-Broom-like Graphs and Applications. Mathematics 13 (2025), 2346. [DOI](https://doi.org/10.3390/math13152346) · [Article](https://www.mdpi.com/2227-7390/13/15/2346) · [Conjecture 1, p. 8](https://www.mdpi.com/2227-7390/13/15/2346/pdf?version=1753265148#page=8).
