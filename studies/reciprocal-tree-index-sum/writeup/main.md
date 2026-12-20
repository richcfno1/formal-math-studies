# A sharp counterexample to Gao’s conjecture on reciprocal indices of trees

*Technical note accompanying the Lean formalization.*

**Result.** A tree index is obtained by summing a symmetric function of the endpoint degrees over the edges. Gao [1] conjectured that if the path and star give opposite extrema for this sum and the sum of the reciprocal weights, their combined value is minimized on the path and maximized on the star. We construct one strictly increasing weight, bounded below by one, that satisfies both hypotheses at every order and violates both conclusions.

The upper bound fails even for trees of arbitrarily large order. For our function the excess above the star has supremum $99/10$. We prove that no finite tree attains this value and give a sequence approaching it.

The construction exploits a quadratic degree sum that ties on stars and double stars. A small negative term breaks the tie while preserving the increase in the reciprocal sum.

**Example.** Compare the star $S_8$ with the balanced double star $D_3$ on the same eight vertices. The double star has two adjacent centers of degree four. The edge joining them compensates for most of the loss in the direct index, while its six leaf edges contribute more to the reciprocal index.

## 1. The proposed implication

Let $T$ be a finite simple tree of order $n$. For a symmetric positive real function $f$ on $[1,\infty)^2$, let

$$I_f(T)=\sum_{uv\in E(T)} f(d_u,d_v),\quad R_f(T)=I_{1/f}(T),\quad J_f=I_f+R_f.$$

Here $d_u$ is the degree of $u$. These are the index and reciprocal index of [1, (1.1)–(1.2)]. Write $P_n$ for the path and $S_n$ for the star. Conjecture 4.1 of [1, p. 546] assumes, for every $T$ of order $n$,

$$I_f(P_n)\leq I_f(T)\leq I_f(S_n),\quad R_f(S_n)\leq R_f(T)\leq R_f(P_n).\qquad (1)$$

The proposed conclusion is $J_f(P_n)\leq J_f(T)\leq J_f(S_n)$. We disprove this general implication. Results for particular indices in [1] and for prescribed matching number in [2] involve different hypotheses.

**Theorem 1.** Put $\phi(u)=u/(1+u)$ and define

$$F(1+u,1+v)=1+\frac{u+v+2uv-\phi(u)\phi(v)}{10},\quad u,v\geq0.\qquad (2)$$

Then $F$ satisfies (1) for every $n$. At order four one has

$$J_F(P_4)-J_F(S_4)=9/440>0.$$

Indeed, $F(1,2)=11/10$, $F(2,2)=11/8$ and $F(1,3)=6/5$. Thus $T=S_4$ violates the proposed lower bound and $T=P_4$ violates the upper bound. The next two sections verify the hypotheses globally.

## 2. The two path bounds

Write $I,R,J$ for the indices of $F$. Formula (2) gives $F(1,1)=1$. In the first variable its derivative is $(1+2v-\phi(v)/(1+u)^2)/10>0$. Symmetry gives strict increase in the other variable as well.

Suppose $n\geq3$. Every edge has at least one endpoint of degree two or more. Writing $x,y$ for its degrees and $q=1/x+1/y$, we claim

$$F(x,y)\ \geq\ \frac{77}{40}-\frac{11q}{20},\qquad \frac{1}{F(x,y)}\ \leq\ \frac{4}{11}(1+q).\qquad (3)$$

If $y=1$, then $F=(x+9)/10$. After clearing positive denominators the two signs follow from $(x-2)(4x-11)\geq0$ and $(x-2)(4x-9)\geq0$. Here integrality of $x\geq2$ matters.

Now take $x,y\geq2$. Both partial derivatives are at least $11/40$ on this region. Starting at $(2,2)$ gives $F(x,y)\geq11(x+y+1)/40$. For instance, the first derivative is bounded below by $(1+2-1/4)/10$ because $0\leq\phi(v)\leq1$. The first bound follows from $x+2/x\geq3$ and its counterpart for $y$. For the second, put $z=x+y\geq4$. Then

$$(z+1)(1+q)\geq(z+1)(1+4/z)=z+5+4/z\geq10.$$

Every vertex contributes one to the sum of $q$ over all edges. Thus (3) sums to bounds depending only on $n$. Both bounds are equalities for edges of types $(1,2)$ and $(2,2)$, precisely the types possible on a path. This proves $I(P_n)\leq I(T)$ and $R(T)\leq R(P_n)$. At orders one and two all trees of each order have the same indices.

## 3. The two star bounds

Root $T$ at a vertex $r$ of maximum degree. Put $w_v=d_v-1$, $a=w_r$, $b_v=w_{p(v)}$ for the parent $p(v)$ of $v\ne r$, and $m=\sum_{v\ne r} w_v$. Since $T$ has $n-1$ edges, $a+m=n-2$. In this section and the next, every unqualified sum runs over $v\ne r$.

**Lemma 2.** The loss in the direct index is given by

$$10(I(S_n)-I(T))=m^2-\sum w_v^2+\sum P_v,\qquad (4)$$

$$P_v=2(a-b_v)w_v+\phi(b_v)\phi(w_v)\ \geq\ \phi(w_v)^2.$$

To see the identity, sum (2) and use

$\sum (b_v+w_v)=\sum_{x\in V(T)} d_xw_x=a^2+\sum w_v^2+n-2.$

The product terms contribute $2am-\sum P_v$ in the expression for $10I(T)$. Subtract this from $10I(S_n)=(n-1)(10+n-2)$ to obtain (4).

For the inequality, if $b_v\geq w_v$ use monotonicity of $\phi$. Otherwise $\phi(w_v)-\phi(b_v)\leq w_v-b_v\leq a-b_v$ and $\phi(w_v)\leq w_v$. This proves the claim. All $w_v$ are nonnegative, so (4) gives $I(T)\leq I(S_n)$.

All star edges have weight $s=F(n-1,1)$. The tangent inequality $1/t\geq2/s-t/s^2$ for $t>0$ now yields

$$R(T)\geq2(n-1)/s-I(T)/s^2\geq(n-1)/s=R(S_n).$$

This completes Theorem 1. Identity (4) also explains the negative term in (2). Omitting it would make the loss on the left of (4) vanish for a double star with its root at either center.

## 4. A uniform bound on the excess

**Theorem 3.** For every finite tree $T$ of order $n$,

$$J(T)-J(S_n)<99/10.\qquad (5)$$

The assertion is immediate for $n\leq2$. Use the notation of Section 3 for larger orders. Each edge from a parent of weight $w$ to a child contributes at most $10/(10+w)$ to $R$. The root has $a+1$ children. Their edges contribute at most $10(a+1)/(10+a)$, which increases with $a$ and is at most $R(S_n)$ because $a\leq n-2$. Each other vertex $v$ has $w_v$ children. Thus

$$R(T)-R(S_n)\leq\sum\frac{10w_v}{10+w_v}.$$

Combine this with (4) and set $N(t)=100t/(10+t)-\phi(t)^2$. Then

$$10(J(T)-J(S_n))\leq\sum N(w_v)+\sum w_v^2-m^2.\qquad (6)$$

For $t\geq0$ one has $N(t)\leq10t$ and $N(t)<99$. The latter follows by multiplying $99-N(t)$ by $(10+t)(1+t)^2$ to obtain $998t^2+1979t+990$.

If every $w_v\leq5$, the right side of (6) is at most $15m-m^2\leq225/4<99$. Otherwise choose one weight $b>5$ and write $h=m-b$. The other weights have sum of squares at most $h^2$. Hence (6) is bounded above by

$$N(b)+10h+b^2+h^2-(b+h)^2=N(b)+(10-2b)h<99.$$

This proves (5).

## 5. Sharpness and infinitely many counterexamples

For an integer $s\geq1$, join the centers of two disjoint copies of $K_{1,s}$ by an edge to form $D_s$. This tree has order $2s+2$. Write $\Delta_s=J(D_s)-J(S_{2s+2})$.

**Theorem 4.** One has $\Delta_s>0$ for every $s\geq1$, and $\Delta_s$ tends to $99/10$.

The $2s$ pendant edges of $D_s$ have weight $1+s/10$, and its central edge has weight $c_s=F(s+1,s+1)$. The star has $2s+1$ edges of weight $1+s/5$. The direct contribution to the difference is $-\phi(s)^2/10$. Adding the three reciprocal terms gives

$$\Delta_s=-\frac{\phi(s)^2}{10}+\frac{20s}{10+s}+\frac{1}{c_s}-\frac{10(2s+1)}{10+2s}.\qquad (7)$$

Only the central edge contributes a product of two nonzero $\phi$ values in (4). The double star concentrates all the nonroot mass at its second center.

For $s=1,2$ these values are $9/440$ and $5542/30555$. For $s\geq3$, the second term minus the last positive fraction in (7) exceeds $1/10$. After multiplication this is equivalent to

$$198s^2-130s-1100>0,$$

which holds at three and increases thereafter. This proves positivity at every order in the family. In addition, (7) gives

$$99/10-200/(10+s)<\Delta_s<99/10,$$

using (5) on the right. Hence $99/10$ is the least real number that can be added to $J(S_n)$ to give an upper bound for $J(T)$ at every order for the single function (2).

## 6. Formal verification and scope

The Lean formalization uses Mathlib’s finite simple trees [3]. Each edge is counted twice and the total divided by two. The reciprocal is taken before summation. We use positive symmetric functions for the counterexample. This subclass suffices for a refutation of the proposed general implication.

| Lean theorem | Result | Section |
|---|---|---|
| `premises` | Both hypotheses for every order | 2–3 |
| `crossing` | Reversal at order four | 1 |
| `Rooted.deficit` | Identity (4) | 3 |
| `universal` | Strict uniform bound | 4 |
| `family` | Every double star $D_s$ | 5 |

`Gao.refute` disproves Conjecture 4.1 and `Gao.sharp` characterizes all real corrections for (2). A separate exact enumeration of the 986 unlabeled trees on two through twelve vertices found 61 violations of the upper bound and one of the lower bound.

The exact arithmetic uses the real numbers in Lean. The comparison at order four checks the path and star sums separately. The independent enumeration uses only rational arithmetic.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses NetworkX. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] W. Gao. The Sum of a Topological Index and Its Reciprocal Index. MATCH Commun. Math. Comput. Chem. 93 (2025), 535–547. [DOI](https://doi.org/10.46793/match.93-2.535G) · [Conjecture 4.1](https://match.pmf.kg.ac.rs/electronic_versions/Match93/n2/match93n2_535-547.pdf#page=12).

[2] Z. Su and H. Deng. On the Sum of Topological Index and Its Reciprocal Index of Trees with Fixed Matching Number. MATCH Commun. Math. Comput. Chem. 98 (2027), 177–196. [Online article](https://match.pmf.kg.ac.rs/electronic_versions/Match98/n1/match98n1_177-196.pdf).

[3] The Mathlib Community. SimpleGraph.IsTree, Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean).
