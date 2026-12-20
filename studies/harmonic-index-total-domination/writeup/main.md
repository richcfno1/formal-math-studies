# A sharp lower bound for the harmonic index of trees under total domination

*Technical note accompanying the Lean formalization.*

**Result.** We disprove the lower bound conjectured by Hasni, Movahedi, Kamarulhaili and Akhbari [1]. We determine its maximum error at each order and prove a sharp replacement using a local recursion for total domination.

Let $T$ be a finite simple tree with $n\geq2$ vertices. A total dominating set meets the open neighborhood of every vertex, including its own members [2]. Write $t=\gamma_t(T)$ for the minimum size of such a set and $d_v$ for the degree of $v$. The harmonic index is

$$H(T)=\sum_{uv\in E(T)}\frac{2}{d_u+d_v}.$$

**Theorem 1.** Every such tree satisfies

$$12H(T)\ \geq\ 7t+10-\frac{24}{n}.\qquad (1)$$

|Tree | Vertices | Minimum total dominating set |
|---|---|---|
| Star | one center and six leaves | center and any leaf |
| Broom | path $oabcd$ and two leaves at $o$ | $o,a,b,c$ |

**Examples of order seven.** Both trees violate the proposed bound, and the star attains equality in (1).

## 1. The conjecture and two counterexamples

Conjecture 1 of [1, p. 185] asserts $H(T)\geq F(n,t)$, where its equation (3) gives

$$F(n,t)=\frac{2n-3t+1}{n-t+1}+\frac{t-1}{2}\left(\frac{2}{n-t+2}+\frac{7}{6}\right).$$

It also predicts the equality cases. The statement imposes no parity restriction. The preceding comparison of two upper bounds assumes $t\leq n/2$. Both families below include arbitrarily large examples satisfying even this restriction.

**Stars.** The center of $K_{1,n-1}$ and one leaf form a minimum total dominating set. No singleton works. Every edge has weight $2/n$, so

$$F(n,2)-H(T)=\frac{7}{12}-\frac{3}{(n-1)n}.\qquad (2)$$

This is positive for every $n\geq3$.

**Brooms.** Let $B_s$ be the path $oabcd$ with $s\geq2$ extra leaves at $o$. The set $\{o,a,b,c\}$ works. A leaf at $o$ and the endpoint $d$ force $o,c$. To dominate $o$ and $c$ one needs two further vertices, since their open neighborhoods are disjoint and avoid $o,c$. Thus $t=4$.

$$H(B_s)=\frac{2s}{s+2}+\frac{2}{s+3}+\frac{5}{3},\quad n=s+5.$$

Substitution yields $F(n,4)-H(B_s)=1/12-1/((s+2)(s+3))>0$. Either family disproves the conjecture. We now prove that (2) is the greatest possible error among all trees of the same order.

## 2. Choosing a total dominating set

For $n=2$ the unique edge has weight one and $t=2$, giving equality in (1). Henceforth $n\geq3$. Choose a root $r$ of maximum degree $D\geq2$. Every vertex $v\ne r$ has a unique parent on its path to $r$. Write $K(v)$ for its children. Every parent has degree at least two.

Starting at the leaves, define two zero-one indicators at each vertex.

$$a_v=1\ \Longleftrightarrow\ b_w=1\ \text{for some }w\in K(v),$$

$$b_v=1\ \Longleftrightarrow\ a_w=0\ \text{for all }w\in K(v).$$

The interpretation of $a_v=1$ is that we select $v$. The condition $b_v=1$ records a request for a selected neighbor. A leaf requests such a neighbor and remains unselected. The two indicators can both equal one.

**Lemma 2.** The number $L=\sum_v a_v+b_r$ satisfies $t\leq L$.

**Proof.** Select all vertices with $a_v=1$. For each nonroot vertex, a request makes its parent selected. A vertex making no request already has a selected child. The same argument covers the root unless it requests a neighbor. In that case add any one of its neighbors to the set. Every vertex now sees a member of the set, as required.

For (1) we will prove the stronger inequality $12H(T)\geq7L+10-24/n$. This approach needs no characterization of minimum total dominating sets. It will suffice to bound contributions from the children and the parent of each vertex.

## 3. Splitting the harmonic sum

An edge joining degrees $p,d$ contributes $R(p,d)=24/(p+d)$ to $12H(T)$. Abbreviate

$$M(d)=R(d,2),\qquad A(d)=R(d,1).$$

For a child $v$ of a vertex of degree $p$, transfer the following amount from $v$ to its parent. The transfer is part of an identity and may exceed the edge contribution.

$$c(p,v)=A(p)\ (a_v=0),\qquad c(p,v)=M(p)+b_v\ (a_v=1).$$

Write $C(v)=\sum_{w\in K(v)}c(d_v,w)$. For a nonroot vertex of degree $d$ and parent degree $p$, define

$$S(v)=C(v)+R(p,d)-c(p,v)-7a_v.$$

At the root let $O=C(r)-7a_r-7b_r$. Put $B=\sum_{v\ne r} S(v)$. Each transfer occurs with both signs, so

$$12H(T)=7L+B+O.\qquad (3)$$

We record three estimates for $C(v)$ when $d=d_v\geq2$ and $k$ is the number of children. First $C(v)\geq kM(d)$, since $A(d)\geq M(d)$. Second, if $b_v=1$, every child is unselected and $C(v)=kA(d)$.

Finally let $e(d)=1$ for $d\leq3$ and zero otherwise. If $a_v=1$, some child makes a request. Its transfer is at least $M(d)+e(d)$ since $A(d)-M(d)\geq1$ at degrees two and three. Thus $C(v)\geq kM(d)+e(d)$.

## 4. Nonnegative contributions away from the root

**Lemma 3.** A nonroot vertex contributes $S(v)\geq0$, increasing to at least two for $d\geq3$. An unselected vertex of degree at least two contributes at least four, increasing to six for $d\geq3$.

**Proof.** Leaves have $S(v)=0$. Take $d\geq2$ and $u=1$ or 2. The difference

$$R(p,u)-R(p,d)=\frac{24(d-u)}{(p+u)(p+d)}$$

is largest at $p=2$ among allowable parent degrees. Hence

$$A(p)-R(p,d)\leq8-M(d),$$

$$M(p)-R(p,d)\leq6-M(d).$$

Applying these inequalities and the three estimates for $C(v)$ with $k=d-1$ yields the table.

| Condition | Lower bound for $S(v)$ | At $d=2,3$ |
|---|---|---|
| $a_v=0$ | $dM(d)-8$ | $4,\ 6.4$ |
| $a_v=b_v=1$ | $(d-1)A(d)+M(d)-14$ | $0,\ 2.8$ |
| $a_v=1,\ b_v=0$ | $dM(d)+e(d)-13$ | $0,\ 2.4$ |

For $d\geq4$, we have $dM(d)=24d/(d+2)\geq16$. Since $A(d)\geq M(d)$, the three entries are then at least eight, two and three respectively. This proves the lemma.

The proof allows equality along a chain of selected vertices of degree two. Such chains explain why a separate counting argument at the root will be useful.

## 5. When a second vertex branches

Write $g(x)=10-24/x$ for $x>0$. Our target in (3) is $B+O\geq g(n)$. Always $B\geq0$ by Lemma 3. Applying the estimates of Section 3 with $k=D$ gives the following three cases.

**A request at the root.** If $b_r=1$, then

$$O\geq DA(D)-14=g(D+1).$$

**No selection or request.** If $a_r=b_r=0$, then $O\geq DM(D)\geq12$ and the target follows at once.

**Selection without a request.** If $a_r=1$ and $b_r=0$, then

$$O\geq DM(D)+e(D)-7.$$

The latter expression is at least six for $D\geq2$, at least eight for $D\geq3$ and at least ten for $D\geq5$. These follow by checking two through four and using monotonicity of $DM(D)$ thereafter.

Now suppose some $x\ne r$ has degree at least three. Then $D\geq3$. If the root makes no request, its contribution is at least eight. The contribution of $x$ is at least two, giving $B+O\geq10$.

Otherwise $O\geq g(4)=4$. Take the first vertex $y$ after the root on the path to $x$. This is an unselected nonleaf, because the root requests a neighbor. If $y=x$, Lemma 3 gives $S(y)\geq6$. If the vertices are distinct, $S(y)+S(x)\geq4+2$. In either case $B\geq6$ and the target holds.

## 6. Counting vertices along the remaining paths

All nonroot vertices now have degree at most two. Let $U$ count the unselected nonroot vertices of degree two, so $B\geq4U$. Give each vertex a value $\ell(v)$ of one if unselected, two if selected and requesting, and three if selected without a request.

For $v\ne r$ let $f_v$ indicate membership among the $U$ vertices. Then

$$1+\sum_{w\in K(v)}\ell(w)\leq\ell(v)+3f_v.$$

This holds for leaves. If $v$ has one child $w$, then $a_v=b_w$ and $b_v=1-a_w$. When selected, $v$ exceeds its child's value by one. Otherwise the right side is four. Summing and canceling gives

$$n\leq1+\sum_{w\in K(r)}\ell(w)+3U.\qquad (4)$$

If $b_r=1$, then $n\leq D+1+3U$. For $U=0$ we have $O\geq g(D+1)\geq g(n)$. For $U=1$, the increase in $g$ is at most

$$g(D+4)-g(D+1)=\frac{72}{(D+1)(D+4)}\leq4\leq B.$$

If $U\geq2$, then $B+O\geq8+g(3)=10$.

Finally suppose $a_r=1$ and $b_r=0$. Some child requests a neighbor, so its value is at most two. Thus $n\leq3D+3U$. If $U\geq1$, then $B+O\geq4+6$. If $U=0$, use $g(6)=6$ for $D=2$ and $g(12)=8$ for $D=3,4$. Larger degrees give $O\geq10$. This proves Theorem 1.

## 7. The maximum error and its limit

**Theorem 4.** Over the trees of order $n\geq2$, the largest value of $F(n,t)-H(T)$ equals

$$E_n=\frac{7}{12}-\frac{3}{(n-1)n}.\qquad (5)$$

A star attains the maximum for each $n$. The smallest constant $c$ for which $H(T)\geq F(n,t)-c$ holds at every order is $7/12$.

**Proof.** Put $q=n-t+1$. Since $2\leq t\leq n$, we have $1\leq q\leq n-1$. Collecting the two fractions gives

$$F(n,t)=2-\frac{2}{q}-\frac{t-1}{q(q+1)}+\frac{7(t-1)}{12}.$$

By Theorem 1,

$$F(n,t)-H(T)\leq\frac{7}{12}+\frac{2}{n}-\frac{2}{q}-\frac{t-1}{q(q+1)}.$$

Replacing $q$ by $n-1$ and $t-1$ by one in the subtracted terms gives (5) as an upper bound. The star computation (2) shows sharpness. The sequence $E_n$ approaches $7/12$ from below. This proves the claim for real constants. The Lean proof uses rational constants and an explicit Archimedean argument.

For example, at order seven a star gives error $43/84$, whereas $B_2$ gives error $1/30$. For fixed $t>2$, the bound in Theorem 1 is strictly stronger than subtracting $E_n$ from $F(n,t)$. Finding the exact minimum of $H$ for every feasible pair $(n,t)$ remains a separate question.

## 8. Formal verification and scope

We use Mathlib trees [3] and exact rational arithmetic. The sum in `index` ranges over ordered adjacent pairs, giving each orientation weight $1/(d_u+d_v)$. Both orientations together give the original edge weight. `Minimum` combines an attaining set with a universal lower bound on its size.

In namespace `Harmonic`, `Harmonic.counterexample` refutes the inequality in Conjecture 1. `Harmonic.sharp` proves the optimal uniform correction over the rationals.

| Lean theorem | Conclusion | Section |
|---|---|---|
| `Broom.counter` | Counterexamples with $t=4$ | 1 |
| `Mark.account` | Identity (3) | 3 |
| `uniform` | Theorem 1 | 2–6 |
| `corrected` | Upper estimate in (5) | 7 |
| `Star.exactGap` | Attainment in (5) | 1, 7 |

Independent enumeration of all 986 unlabeled trees of orders 2 through 12 found 16 violations, all with even $t$.

The case restricted to odd $t$ and the original equality classification are left open here.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses NetworkX. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] R. Hasni, F. Movahedi, H. Kamarulhaili and M. H. Akhbari. Sharp Upper Bound for Harmonic Index of Trees with Given Total Domination Number. Ars Combinatoria 159 (2024), 179–186. [DOI](https://doi.org/10.61091/ars159-15) · [Conjecture 1, p. 185](https://combinatorialpress.com/article/ars/sharp-upper-bound-for-harmonic-index-of-trees-with-given-total-domination-number.pdf#page=7).

[2] M. A. Henning. A survey of selected recent results on total domination in graphs. Discrete Mathematics 309 (2009), 32–63. [DOI](https://doi.org/10.1016/j.disc.2007.12.044).

[3] The Mathlib Community. SimpleGraph.IsTree, Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean).
