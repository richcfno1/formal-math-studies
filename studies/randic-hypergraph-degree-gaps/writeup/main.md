# Large degree gaps at Randić sum maxima in uniform hypergraphs

*Technical note accompanying the Lean formalization.*

**Result.** Gao [1] predicted that between successive complete sizes a connected hypergraph maximizing the sum of the Randić index and its reciprocal index should have degrees differing by at most one. We disprove this prediction for every uniformity $k\geq3$. If $m=\binom{n}{k}+r$ and $1\leq r\leq n/(2k)$, the largest and smallest degrees of any maximizer differ by at least $(n-3)/2$.

The argument works both for unrestricted competition and for connected competitors. We show first that a maximizing edge family has diameter at most two on the vertices it uses.

**An example.** Take the twenty triples on six vertices and add one triple through a seventh. A balanced system of twenty-one triples on seven vertices would have degree nine everywhere.

The degree lists are $(11,11,10,10,10,10,1)$ and $(9,9,9,9,9,9,9)$. The twenty old triples alone contribute at least $20\sqrt{10^3}$, exceeding the balanced score $21(27+1/27)$.

## 1. The fixed size problem

Let $H=(V,E)$ be a finite hypergraph with distinct edges of size $k\geq2$. Write $m=|E|$ and let $d(v)$ count the edges containing $v$. Gao [1, equations (1) and (2)] studies the sum $J=R+RR$ defined by

$$P_e=\prod_{v\in e}d(v),\qquad J(H)=\sum_{e\in E}\left(\frac{1}{\sqrt{P_e}}+\sqrt{P_e}\right).\qquad (1)$$

The reciprocal is taken at each edge. The exponent is $1/2$ for every $k$. Theorem 5.1 of [1] fixes the order. Conjecture 5.1 instead fixes $m\geq3$ and allows the order to vary. It concerns a connected maximizer and predicts two conclusions.

**(i)** At $m=\binom{n}{k}$ the maximizer is the complete hypergraph on $n$ vertices.

**(ii)** Between $\binom{n}{k}$ and $\binom{n+1}{k}$, strictly, it has $n+1$ vertices and degree range at most one.

**Theorem 1.** For integers $k,n,r$ with $k\geq3$ and $1\leq r\leq n/(2k)$, put

$$C=\binom{n}{k},\qquad D=\binom{n-1}{k-1},\qquad m=C+r.\qquad (2)$$

Connected maximizers exist. Each has maximum degree $\Delta$ and minimum degree $\delta$ satisfying

$$\Delta\geq D,\qquad n(\Delta-\delta)\geq D-kr,\qquad 2(\Delta-\delta)\geq n-3.\qquad (3)$$

Here $n\geq6$, so the degree condition in (ii) fails. This refutes the conjecture. We leave (i) undecided.

## 2. Existence and short paths

**Lemma 2.** For fixed $k\geq2$ and $m>0$, if a family of $m$ edges of size $k$ exists, a maximizing family exists. Between any two of its incident vertices there is a path of length at most two.

Every $P_e$ is an integer from $1$ to $m^k$. Each score is a sum of $m$ numbers from a fixed finite set. Taking the largest realized score proves existence even though the order is unrestricted.

Suppose vertices $x,y$ of positive degree cannot be joined in two steps or fewer. Every edge through $x$ is disjoint from every edge through $y$. Indeed, an intersection gives either a common edge or a pair of edges meeting at a third vertex.

Identify $y$ with $x$. No edge shrinks, as none contains both. Nor can two edges coincide after the change. Such a collision would require an edge through $x$ and an edge through $y$ with the same other $k-1$ vertices, contradicting disjointness since $k\geq2$.

Each old vertex maps to a vertex of at least its old degree. The degree at $x$ strictly increases. Thus every edge product weakly increases and one increases strictly. The summand in (1) is strictly increasing on the relevant range. For $1\leq a<b$,

$$\left(b+\frac{1}{b}\right)-\left(a+\frac{1}{a}\right)=\frac{(b-a)(ab-1)}{ab}>0.$$

Apply this with the square roots of the products. The score increases, a contradiction proving the lemma.

Removing isolated vertices preserves the score. A global maximum therefore has a connected representative. The connected and unrestricted optimal values coincide.

## 3. Forcing a large degree

As $2k\leq n$, the binomial coefficients of row $n-1$ are nondecreasing from position $2$ through $k-1$. Consequently

$$D\geq\binom{n-1}{2}>n,\qquad kC=nD,\qquad 2rD\leq C.\qquad (4)$$

Pascal’s identity gives $\binom{n+1}{k}-C=\binom{n}{k-1}\geq D>r$. Thus (2) lies strictly in the range of (ii). Take the complete family on $n$ vertices and add any $r$ distinct new edges on $n+1$ vertices. They all contain the new vertex. Each old vertex lies in at least $D$ edges, one for each choice of $k-1$ other old vertices.

Put $z=\sqrt{D^{k-2}}$. By (4) and $k\geq3$, we have $z\geq2$. The old edges alone give a lower bound on the maximum,

$$J_{\max}\geq C\sqrt{D^k}=CDz.\qquad (5)$$

Now suppose all degrees are at most $D-1$. Each reciprocal square root is at most one, and the square root of the degree product is at most $(D-1)z$. Hence the score is at most

$$(C+r)(1+(D-1)z).\qquad (6)$$

Subtracting (6) from (5) gives

$$(C-rD+r)z-C-r\ \geq\ C-2rD+r\ \geq\ r>0.$$

Here $C-rD+r>0$ by (4). The strict separation proves $\Delta\geq D$. We need no assumption about the order of a maximizer.

## 4. Degree range

A simple $k$-uniform hypergraph on at most $n$ vertices has at most $C$ edges. Every competitor in (2) therefore uses at least $n+1$ vertices. In a connected maximizer, select a vertex of degree $\Delta$. The remaining vertices contribute at least $n\delta$ to the sum of degrees. Counting incidences gives

$$D+n\delta\leq\Delta+n\delta\leq km=nD+kr\leq n\Delta+kr.$$

This proves the middle inequality of (3). To obtain a bound uniform in $k$, use (4) together with $2kr\leq n$. Then

$$2n(\Delta-\delta)\geq 2D-2kr\geq(n-1)(n-2)-n=n(n-4)+2.$$

Since the left side is a multiple of $n$, division and integrality give $2(\Delta-\delta)\geq n-3$. This completes the proof of Theorem 1.

**Consequence.** Even a fixed additive relaxation of the proposed degree range fails as $n$ grows. For a fixed $k>3$, the middle bound in (3) is stronger still. It grows on the order of $n^{k-2}$ after division by $n$, uniformly in the allowed choices of $r$.

For the opening example, $C=20$, $D=10$ and $m=21$. Formula (3) forces a degree range of at least two. Our construction provides a lower bound for the optimal score. The proof does not claim that this particular competitor is optimal, or determine whether the order prediction alone holds in general.

## 5. An independent enumeration

For a smaller test outside (2), consider five triples. With $n=4$, the size lies between four and ten. The prediction requires exactly five vertices, each of degree three.

Give the five edges distinct labels. Represent every incident vertex by the nonempty set of labels of the edges containing it. Sort this multiset to remove dependence on vertex names. When adding an edge, choose up to three old vertices and supply new ones for the remaining places. Reject an edge already present. This procedure covers all families by deleting the last edge and any vertices it alone uses.

The script [`example.py`](../scripts/example.py) checks the resulting counts by a second method. With $i$ labels, the coefficient of $(x_1\cdots x_i)^3$ in

$$\prod_{\varnothing\neq S\subseteq\{1,\ldots,i\}}\left(1-\prod_{j\in S}x_j\right)^{-1}$$

counts multisets allowing repeated edges. Partition the labels by equality of their edges. A partition into $t$ blocks contributes the count for $t$ distinct labeled triples. Inverting this triangular relation gives 28,344 cases at $i=5$.

| Type | Degree list | Score interval |
|---|---|---|
| Maximizer | $1,3,3,4,4$ | $(30.728,30.729)$ |
| Predicted | $3,3,3,3,3$ | $(26.943,26.944)$ |

Integer square roots bound each $\sqrt{(P_e+1)^2/P_e}$ to width $10^{-12}$. The thirty winning cases all have products $16,36,36,48,48$. The vertex of degree one lies with the two of degree four. The other four triples exhaust the remaining four vertices’ triples. This determines a single connected isomorphism type.

## 6. Formalization and scope

Lean uses a finite set of natural vertex labels and a finite set of finite edges. Any finite vertex set can be numbered this way. `Legal` allows isolated vertices. A path is built one step at a time with a fresh vertex and a fresh edge, as required by [1, p. 7]. A connected competitor with a nonempty edge family has no isolated vertex.

| Lean theorem | Result | Section |
|---|---|---|
| `realized` | Existence | 2 |
| `diameter` | Short paths | 2 |
| `forces` | $\Delta\geq D$ | 3 |
| `strongSpread` | $n(\Delta-\delta)\geq D-kr$ | 4 |
| `gap` | Degree range for both classes | 4 |

`Randic.printed` negates Conjecture 5.1 with all competitors, as printed on page 14. `Randic.restricted` treats connected competitors, as suggested by the preceding discussion. `Randic.family` gives a common witness for both.

Section 5 is a separate computational check. The general disproof uses no numerical approximations or enumeration.

For verification commands see the [study README](../README.md). The separate [`example.py`](../scripts/example.py) program uses the Python standard library. The [proof guide](proof-guide.md) outlines the argument.

### References

[1] W. Gao. On the Sum of the Randić Index and the Reciprocal Randić Index of Uniform Hypergraphs. Discrete Math. Lett. 17 (2026), 7–14. [DOI](https://doi.org/10.47443/dml.2025.164) · [Formula (2)](https://www.dmlett.com/archive/v17/DML26_v17_pp7-14.pdf#page=2) · [Conjecture 5.1](https://www.dmlett.com/archive/v17/DML26_v17_pp7-14.pdf#page=8).

[2] The Mathlib Community. Mathlib for Lean 4. [Source](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
